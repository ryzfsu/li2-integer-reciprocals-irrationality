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
def q11EdgeS002G026082P06U : Rat := ((6993455955011769997929 : Rat) / 5033510732905781605000)
def q11EdgeS002G026082P06LogArgument : Rat := ((49787094366845634523116443967241248664289041 : Rat) / 25336230298277698684051810035956376025000000)
def q11EdgeS002G026082P06AtanArgument : Rat := ((6993455955011769997929 : Rat) / 937373016550000000000)
theorem q11EdgeS002G026082P06U_exact : q11EdgeS002G026082X - pinnedEdge 6 = q11EdgeS002G026082P06U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 32 - (32 : Int) * 5033510732905781605000) * (5033510732905781605000 : Int) = (6993455955011769997929 : Int) * 5033510732905781605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G026082X - pinnedEdge 6) = N3.frac (6993455955011769997929) (5033510732905781605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082P06U = N3.frac (6993455955011769997929) (5033510732905781605000) := rfl
  have hInt9 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6993455955011769997929 : Int) * 5033510732905781605000 = (6993455955011769997929 : Int) * 5033510732905781605000 := rfl
  have hBridge12 : (q11EdgeS002G026082X - pinnedEdge 6) = q11EdgeS002G026082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082P06LogArgument_exact : q11EdgeS002G026082P06U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082P06LogArgument := by
  have hBridge1 : q11EdgeS002G026082P06U = N3.frac (6993455955011769997929) (5033510732905781605000) := rfl
  have hInt2 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6993455955011769997929 : Int) * (6993455955011769997929 : Int) * (25336230298277698684051810035956376025000000 : Int) = (48908426194689587949213943967241248664289041 : Int) * 5033510732905781605000 * 5033510732905781605000 := rfl
  have hBridge6 : (q11EdgeS002G026082P06U * q11EdgeS002G026082P06U) = N3.frac (48908426194689587949213943967241248664289041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06U ^ 2) = (q11EdgeS002G026082P06U * q11EdgeS002G026082P06U) := pow_two q11EdgeS002G026082P06U
  have hBridge8 : (q11EdgeS002G026082P06U ^ 2) = N3.frac (48908426194689587949213943967241248664289041) (25336230298277698684051810035956376025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((48908426194689587949213943967241248664289041 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 25336230298277698684051810035956376025000000) * (25336230298277698684051810035956376025000000 : Int) = (49787094366845634523116443967241248664289041 : Int) * 25336230298277698684051810035956376025000000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082P06U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (49787094366845634523116443967241248664289041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082P06LogArgument = N3.frac (49787094366845634523116443967241248664289041) (25336230298277698684051810035956376025000000) := rfl
  have hInt23 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49787094366845634523116443967241248664289041 : Int) * 25336230298277698684051810035956376025000000 = (49787094366845634523116443967241248664289041 : Int) * 25336230298277698684051810035956376025000000 := rfl
  have hBridge26 : ((q11EdgeS002G026082P06U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082P06AtanArgument_exact : q11EdgeS002G026082P06U / q11EdgeS002G026082Y = q11EdgeS002G026082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G026082P06U = N3.frac (6993455955011769997929) (5033510732905781605000) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6993455955011769997929 : Int) * 1006702146581156321 * (937373016550000000000 : Int) = (6993455955011769997929 : Int) * 5033510732905781605000 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082P06U / q11EdgeS002G026082Y) = N3.frac (6993455955011769997929) (937373016550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082P06AtanArgument = N3.frac (6993455955011769997929) (937373016550000000000) := rfl
  have hInt10 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6993455955011769997929 : Int) * 937373016550000000000 = (6993455955011769997929 : Int) * 937373016550000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082P06U / q11EdgeS002G026082Y) = q11EdgeS002G026082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082P06LogK : Int := 1
def q11EdgeS002G026082P06LogDown : Rat := ((540150295891 : Rat) / 549755813888)
def q11EdgeS002G026082P06LogUp : Rat := ((1080300591783 : Rat) / 1099511627776)
def q11EdgeS002G026082P06LogY : Rat := ((-9605517997 : Rat) / 1089906109779)
theorem q11EdgeS002G026082P06LogK_exact : logRed q11EdgeS002G026082P06LogArgument = q11EdgeS002G026082P06LogK := by
  have hBridge1 : q11EdgeS002G026082P06LogArgument = N3.frac (49787094366845634523116443967241248664289041) (25336230298277698684051810035956376025000000) := rfl
  have hInt2 : (25336230298277698684051810035956376025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5734766418488469543902148495423586532728561 : Int) * 49787094366845634523116443967241248664289041 + (-11269133311774152915839265518050742441123316 : Int) * 25336230298277698684051810035956376025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082P06LogArgument.num = (49787094366845634523116443967241248664289041 : Int) ∧ q11EdgeS002G026082P06LogArgument.den = (25336230298277698684051810035956376025000000 : Nat) := N3.canonical hInt2 (5734766418488469543902148495423586532728561) (-11269133311774152915839265518050742441123316) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49787094366845634523116443967241248664289041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49787094366845634523116443967241248664289041 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49787094366845634523116443967241248664289041 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25336230298277698684051810035956376025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25336230298277698684051810035956376025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25336230298277698684051810035956376025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50672460596555397368103620071912752050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49787094366845634523116443967241248664289041 : Int) * 1 * (50672460596555397368103620071912752050000000 : Int) = (49787094366845634523116443967241248664289041 : Int) * 25336230298277698684051810035956376025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082P06LogArgument / pow2z (1 : Int)) = N3.frac (49787094366845634523116443967241248664289041) (50672460596555397368103620071912752050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50672460596555397368103620071912752050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50672460596555397368103620071912752049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49787094366845634523116443967241248664289041 : Int) * 3 ≤ (4 : Int) * 50672460596555397368103620071912752050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53328559285684685903065148385927262207132877 rfl
  have hBridge42 : (q11EdgeS002G026082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50672460596555397368103620071912752050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50672460596555397368103620071912752049999999 rfl
  have hInt45 : (2 : Int) * 50672460596555397368103620071912752050000000 ≤ (49787094366845634523116443967241248664289041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48016361907426108833142091757898241892867123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G026082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G026082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49787094366845634523116443967241248664289041 : Int) - (Nat.log2 25336230298277698684051810035956376025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G026082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G026082P06LogDown_exact : rdn (q11EdgeS002G026082P06LogArgument / pow2z q11EdgeS002G026082P06LogK) = q11EdgeS002G026082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G026082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P06LogArgument = N3.frac (49787094366845634523116443967241248664289041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50672460596555397368103620071912752050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49787094366845634523116443967241248664289041 : Int) * 1 * (50672460596555397368103620071912752050000000 : Int) = (49787094366845634523116443967241248664289041 : Int) * 25336230298277698684051810035956376025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P06LogArgument / pow2z q11EdgeS002G026082P06LogK) = N3.frac (49787094366845634523116443967241248664289041) (50672460596555397368103620071912752050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50672460596555397368103620071912752050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1080300591782 : Int) * 50672460596555397368103620071912752050000000 ≤ (49787094366845634523116443967241248664289041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18891173522836752030281102675995578568002816 rfl
  have hInt18 : (49787094366845634523116443967241248664289041 : Int) * 1099511627776 < ((1080300591782 : Int)+1) * 50672460596555397368103620071912752050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31781287073718645337822517395917173481997183 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082P06LogArgument / pow2z q11EdgeS002G026082P06LogK)) = N3.frac (1080300591782) 1099511627776 := root129_rdn_cert (1080300591782 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P06LogDown = N3.frac (540150295891) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080300591782 : Int) * 549755813888 = (540150295891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082P06LogArgument / pow2z q11EdgeS002G026082P06LogK)) = q11EdgeS002G026082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P06LogUp_exact : rup (q11EdgeS002G026082P06LogArgument / pow2z q11EdgeS002G026082P06LogK) = q11EdgeS002G026082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G026082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P06LogArgument = N3.frac (49787094366845634523116443967241248664289041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50672460596555397368103620071912752050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49787094366845634523116443967241248664289041 : Int) * 1 * (50672460596555397368103620071912752050000000 : Int) = (49787094366845634523116443967241248664289041 : Int) * 25336230298277698684051810035956376025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P06LogArgument / pow2z q11EdgeS002G026082P06LogK) = N3.frac (49787094366845634523116443967241248664289041) (50672460596555397368103620071912752050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50672460596555397368103620071912752050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1080300591783 : Int)-1) * 50672460596555397368103620071912752050000000 < (49787094366845634523116443967241248664289041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18891173522836752030281102675995578568002815 rfl
  have hInt18 : (49787094366845634523116443967241248664289041 : Int) * 1099511627776 ≤ (1080300591783 : Int) * 50672460596555397368103620071912752050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31781287073718645337822517395917173481997184 rfl
  have hBridge19 : (rup (q11EdgeS002G026082P06LogArgument / pow2z q11EdgeS002G026082P06LogK)) = N3.frac (1080300591783) 1099511627776 := root129_rup_cert (1080300591783 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P06LogUp = N3.frac (1080300591783) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1080300591783 : Int) * 1099511627776 = (1080300591783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082P06LogArgument / pow2z q11EdgeS002G026082P06LogK)) = q11EdgeS002G026082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P06LogY_exact : logCoordinate q11EdgeS002G026082P06LogDown = q11EdgeS002G026082P06LogY := by
  have hBridge1 : q11EdgeS002G026082P06LogDown = N3.frac (540150295891) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((540150295891 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-9605517997 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082P06LogDown - (1 : Rat)) = N3.frac (-9605517997) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((540150295891 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1089906109779 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082P06LogDown + (1 : Rat)) = N3.frac (1089906109779) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-9605517997 : Int) * 549755813888 * (1089906109779 : Int) = (-9605517997 : Int) * 549755813888 * (1089906109779 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082P06LogDown - (1 : Rat)) / (q11EdgeS002G026082P06LogDown + (1 : Rat))) = N3.frac (-9605517997) (1089906109779) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082P06LogDown = ((q11EdgeS002G026082P06LogDown - (1 : Rat)) / (q11EdgeS002G026082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082P06LogDown = N3.frac (-9605517997) (1089906109779) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt23 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-9605517997 : Int) * 1089906109779 = (-9605517997 : Int) * 1089906109779 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082P06LogDown = q11EdgeS002G026082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082P06LogH0 : Rat := ((303557935705835659397821263308137899966217260160171570032663087639451860622519505814528859744440352612858630810740806979364 : Rat) / 303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795)
def q11EdgeS002G026082P06LogH1 : Rat := ((85182652099155274695359578116395635511644936477915965684000620270172081530968056103143179351886841 : Rat) / 255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995)
def q11EdgeS002G026082P06LogH2 : Rat := ((43025714265833103829397474274088769489519318721841639451527492579088882464 : Rat) / 215116635966910139526168097007766104529074655587430601452568659713020506195)
def q11EdgeS002G026082P06LogH3 : Rat := ((5174328728320754095570897196946594459485866321805 : Rat) / 36218112972108195570552228952629940409943180150879)
def q11EdgeS002G026082P06LogH4 : Rat := ((483988111231609104138716 : Rat) / 4355616203156509864572417)
def q11EdgeS002G026082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P06LogP1 : Rat := ((92265975990690892009 : Rat) / 1187895328133593599428841)
def q11EdgeS002G026082P06LogP2 : Rat := ((8513010325514748131128631059588100056081 : Rat) / 1411095310601618009242294634518049626361422603281)
def q11EdgeS002G026082P06LogP3 : Rat := ((785461206302447406264044273240968354414265820655428814756729 : Rat) / 1676233527014884204100011145515060554772010303278680011318716828932627321)
def q11EdgeS002G026082P06LogP4 : Rat := ((72471344802320717935409945865278790405140858289558137216591178515520475345078561 : Rat) / 1991189975601876802868621453857829588490681672301360631701554873193803753353963143974415111964961)
def q11EdgeS002G026082P06LogP5 : Rat := ((6686639359544004530313503504689730359914412510360461247646784231702684367998671052781546685272119049 : Rat) / 2365325269443913678146493236415200458596705712011017943565415522619863921223512510296967315744738258954727252914804840201)
def q11EdgeS002G026082P06LogP6 : Rat := ((616949306606095845042930772150336911623620871865903505248041310308543805996544296801549706331367810618970578551450779441 : Rat) / 2809758837088758532870520625903731159282368945056717085162004050677814369550960442993645950455384169319145377229816343195230689780309295875637041)
theorem q11EdgeS002G026082P06LogH6_exact : hsum (q11EdgeS002G026082P06LogY ^ 2) 6 0 = q11EdgeS002G026082P06LogH6 := by
  have hBridge1 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt2 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge6 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge8 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082P06LogH5_exact : hsum (q11EdgeS002G026082P06LogY ^ 2) 5 1 = q11EdgeS002G026082P06LogH5 := by
  have hBridge1 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt2 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge6 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge8 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92265975990690892009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1187895328133593599428841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH6)) = q11EdgeS002G026082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P06LogY ^ 2) 5 0 q11EdgeS002G026082P06LogH6 q11EdgeS002G026082P06LogH5 q11EdgeS002G026082P06LogH6_exact hBridge32
theorem q11EdgeS002G026082P06LogH4_exact : hsum (q11EdgeS002G026082P06LogY ^ 2) 4 2 = q11EdgeS002G026082P06LogH4 := by
  have hBridge1 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt2 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge6 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge8 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P06LogH4 = N3.frac (483988111231609104138716) (4355616203156509864572417) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13066848609469529593717251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92265975990690892009 : Int) * (1 : Int) * (13066848609469529593717251 : Int) = (92265975990690892009 : Int) * 1187895328133593599428841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH5) = N3.frac (92265975990690892009) (13066848609469529593717251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13066848609469529593717251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4355616203156509864572417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13066848609469529593717251 + (92265975990690892009 : Int) * 9) * (4355616203156509864572417 : Int) = (483988111231609104138716 : Int) * 9 * 13066848609469529593717251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH5)) = N3.frac (483988111231609104138716) (4355616203156509864572417) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4355616203156509864572417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4355616203156509864572417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (483988111231609104138716 : Int) * 4355616203156509864572417 = (483988111231609104138716 : Int) * 4355616203156509864572417 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH5)) = q11EdgeS002G026082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P06LogY ^ 2) 4 1 q11EdgeS002G026082P06LogH5 q11EdgeS002G026082P06LogH4 q11EdgeS002G026082P06LogH5_exact hBridge32
theorem q11EdgeS002G026082P06LogH3_exact : hsum (q11EdgeS002G026082P06LogY ^ 2) 3 3 = q11EdgeS002G026082P06LogH3 := by
  have hBridge1 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt2 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge6 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge8 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P06LogH3 = N3.frac (5174328728320754095570897196946594459485866321805) (36218112972108195570552228952629940409943180150879) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P06LogH4 = N3.frac (483988111231609104138716) (4355616203156509864572417) := rfl
  have hInt19 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4355616203156509864572417 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5174016138872599367221746993232848629991882878697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92265975990690892009 : Int) * (483988111231609104138716 : Int) * (5174016138872599367221746993232848629991882878697 : Int) = (44655635450675478450029101963689927711920444 : Int) * 1187895328133593599428841 * 4355616203156509864572417 := rfl
  have hBridge23 : ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH4) = N3.frac (44655635450675478450029101963689927711920444) (5174016138872599367221746993232848629991882878697) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5174016138872599367221746993232848629991882878697 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36218112972108195570552228952629940409943180150879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5174016138872599367221746993232848629991882878697 + (44655635450675478450029101963689927711920444 : Int) * 7) * (36218112972108195570552228952629940409943180150879 : Int) = (5174328728320754095570897196946594459485866321805 : Int) * 7 * 5174016138872599367221746993232848629991882878697 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH4)) = N3.frac (5174328728320754095570897196946594459485866321805) (36218112972108195570552228952629940409943180150879) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36218112972108195570552228952629940409943180150879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36218112972108195570552228952629940409943180150879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5174328728320754095570897196946594459485866321805 : Int) * 36218112972108195570552228952629940409943180150879 = (5174328728320754095570897196946594459485866321805 : Int) * 36218112972108195570552228952629940409943180150879 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH4)) = q11EdgeS002G026082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P06LogY ^ 2) 3 2 q11EdgeS002G026082P06LogH4 q11EdgeS002G026082P06LogH3 q11EdgeS002G026082P06LogH4_exact hBridge32
theorem q11EdgeS002G026082P06LogH2_exact : hsum (q11EdgeS002G026082P06LogY ^ 2) 2 4 = q11EdgeS002G026082P06LogH2 := by
  have hBridge1 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt2 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge6 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge8 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P06LogH2 = N3.frac (43025714265833103829397474274088769489519318721841639451527492579088882464) (215116635966910139526168097007766104529074655587430601452568659713020506195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P06LogH3 = N3.frac (5174328728320754095570897196946594459485866321805) (36218112972108195570552228952629940409943180150879) := rfl
  have hInt19 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36218112972108195570552228952629940409943180150879 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43023327193382027905233619401553220905814931117486120290513731942604101239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92265975990690892009 : Int) * (5174328728320754095570897196946594459485866321805 : Int) * (43023327193382027905233619401553220905814931117486120290513731942604101239 : Int) = (477414490215184832770974507109716740877520871103832202752127296956245 : Int) * 1187895328133593599428841 * 36218112972108195570552228952629940409943180150879 := rfl
  have hBridge23 : ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH3) = N3.frac (477414490215184832770974507109716740877520871103832202752127296956245) (43023327193382027905233619401553220905814931117486120290513731942604101239) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43023327193382027905233619401553220905814931117486120290513731942604101239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (215116635966910139526168097007766104529074655587430601452568659713020506195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43023327193382027905233619401553220905814931117486120290513731942604101239 + (477414490215184832770974507109716740877520871103832202752127296956245 : Int) * 5) * (215116635966910139526168097007766104529074655587430601452568659713020506195 : Int) = (43025714265833103829397474274088769489519318721841639451527492579088882464 : Int) * 5 * 43023327193382027905233619401553220905814931117486120290513731942604101239 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH3)) = N3.frac (43025714265833103829397474274088769489519318721841639451527492579088882464) (215116635966910139526168097007766104529074655587430601452568659713020506195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (215116635966910139526168097007766104529074655587430601452568659713020506195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (215116635966910139526168097007766104529074655587430601452568659713020506195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43025714265833103829397474274088769489519318721841639451527492579088882464 : Int) * 215116635966910139526168097007766104529074655587430601452568659713020506195 = (43025714265833103829397474274088769489519318721841639451527492579088882464 : Int) * 215116635966910139526168097007766104529074655587430601452568659713020506195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH3)) = q11EdgeS002G026082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P06LogY ^ 2) 2 3 q11EdgeS002G026082P06LogH3 q11EdgeS002G026082P06LogH2 q11EdgeS002G026082P06LogH3_exact hBridge32
theorem q11EdgeS002G026082P06LogH1_exact : hsum (q11EdgeS002G026082P06LogY ^ 2) 1 5 = q11EdgeS002G026082P06LogH1 := by
  have hBridge1 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt2 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge6 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge8 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P06LogH1 = N3.frac (85182652099155274695359578116395635511644936477915965684000620270172081530968056103143179351886841) (255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P06LogH2 = N3.frac (43025714265833103829397474274088769489519318721841639451527492579088882464) (215116635966910139526168097007766104529074655587430601452568659713020506195) := rfl
  have hInt19 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (215116635966910139526168097007766104529074655587430601452568659713020506195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92265975990690892009 : Int) * (43025714265833103829397474274088769489519318721841639451527492579088882464 : Int) * (255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995 : Int) = (3969809519433683757438145810703115099109385024427550100772916881587637492966055348755117830176 : Int) * 1187895328133593599428841 * 215116635966910139526168097007766104529074655587430601452568659713020506195 := rfl
  have hBridge23 : ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH2) = N3.frac (3969809519433683757438145810703115099109385024427550100772916881587637492966055348755117830176) (255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995 + (3969809519433683757438145810703115099109385024427550100772916881587637492966055348755117830176 : Int) * 3) * (255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995 : Int) = (85182652099155274695359578116395635511644936477915965684000620270172081530968056103143179351886841 : Int) * 3 * 255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH2)) = N3.frac (85182652099155274695359578116395635511644936477915965684000620270172081530968056103143179351886841) (255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85182652099155274695359578116395635511644936477915965684000620270172081530968056103143179351886841 : Int) * 255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995 = (85182652099155274695359578116395635511644936477915965684000620270172081530968056103143179351886841 : Int) * 255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH2)) = q11EdgeS002G026082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P06LogY ^ 2) 1 4 q11EdgeS002G026082P06LogH2 q11EdgeS002G026082P06LogH1 q11EdgeS002G026082P06LogH2_exact hBridge32
theorem q11EdgeS002G026082P06LogH0_exact : hsum (q11EdgeS002G026082P06LogY ^ 2) 0 6 = q11EdgeS002G026082P06LogH0 := by
  have hBridge1 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt2 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge6 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge8 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P06LogH0 = N3.frac (303557935705835659397821263308137899966217260160171570032663087639451860622519505814528859744440352612858630810740806979364) (303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P06LogH1 = N3.frac (85182652099155274695359578116395635511644936477915965684000620270172081530968056103143179351886841) (255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995) := rfl
  have hInt19 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92265975990690892009 : Int) * (85182652099155274695359578116395635511644936477915965684000620270172081530968056103143179351886841 : Int) * (303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795 : Int) = (7859460533404035687964634853841112973360452090933941768095569902657398835400326418054223865609380335300020007519153569 : Int) * 1187895328133593599428841 * 255536046868907523034806419911754797189637481278674614401699542059871481680425270143383272702169995 := rfl
  have hBridge23 : ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH1) = N3.frac (7859460533404035687964634853841112973360452090933941768095569902657398835400326418054223865609380335300020007519153569) (303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795 + (7859460533404035687964634853841112973360452090933941768095569902657398835400326418054223865609380335300020007519153569 : Int) * 1) * (303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795 : Int) = (303557935705835659397821263308137899966217260160171570032663087639451860622519505814528859744440352612858630810740806979364 : Int) * 1 * 303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH1)) = N3.frac (303557935705835659397821263308137899966217260160171570032663087639451860622519505814528859744440352612858630810740806979364) (303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303557935705835659397821263308137899966217260160171570032663087639451860622519505814528859744440352612858630810740806979364 : Int) * 303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795 = (303557935705835659397821263308137899966217260160171570032663087639451860622519505814528859744440352612858630810740806979364 : Int) * 303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P06LogY ^ 2) * q11EdgeS002G026082P06LogH1)) = q11EdgeS002G026082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P06LogY ^ 2) 0 5 q11EdgeS002G026082P06LogH1 q11EdgeS002G026082P06LogH0 q11EdgeS002G026082P06LogH1_exact hBridge32
theorem q11EdgeS002G026082P06LogP0_exact : (q11EdgeS002G026082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P06LogP0 := by
  have hBridge1 : q11EdgeS002G026082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082P06LogP1_exact : (q11EdgeS002G026082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P06LogP1 := by
  have hBridge1 : q11EdgeS002G026082P06LogP1 = N3.frac (92265975990690892009) (1187895328133593599428841) := rfl
  have hBridge2 : q11EdgeS002G026082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt4 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge8 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge10 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92265975990690892009 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1 * 1187895328133593599428841 := rfl
  have hBridge15 : (q11EdgeS002G026082P06LogP0 * (q11EdgeS002G026082P06LogY ^ 2)) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92265975990690892009 : Int) * 1187895328133593599428841 = (92265975990690892009 : Int) * 1187895328133593599428841 := rfl
  have hBridge19 : (q11EdgeS002G026082P06LogP0 * (q11EdgeS002G026082P06LogY ^ 2)) = q11EdgeS002G026082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P06LogY ^ 2) 0 q11EdgeS002G026082P06LogP0 q11EdgeS002G026082P06LogP1 q11EdgeS002G026082P06LogP0_exact hBridge19
theorem q11EdgeS002G026082P06LogP2_exact : (q11EdgeS002G026082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P06LogP2 := by
  have hBridge1 : q11EdgeS002G026082P06LogP2 = N3.frac (8513010325514748131128631059588100056081) (1411095310601618009242294634518049626361422603281) := rfl
  have hBridge2 : q11EdgeS002G026082P06LogP1 = N3.frac (92265975990690892009) (1187895328133593599428841) := rfl
  have hBridge3 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt4 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge8 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge10 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge9.trans hBridge8
  have hInt11 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1411095310601618009242294634518049626361422603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92265975990690892009 : Int) * (92265975990690892009 : Int) * (1411095310601618009242294634518049626361422603281 : Int) = (8513010325514748131128631059588100056081 : Int) * 1187895328133593599428841 * 1187895328133593599428841 := rfl
  have hBridge15 : (q11EdgeS002G026082P06LogP1 * (q11EdgeS002G026082P06LogY ^ 2)) = N3.frac (8513010325514748131128631059588100056081) (1411095310601618009242294634518049626361422603281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1411095310601618009242294634518049626361422603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1411095310601618009242294634518049626361422603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8513010325514748131128631059588100056081 : Int) * 1411095310601618009242294634518049626361422603281 = (8513010325514748131128631059588100056081 : Int) * 1411095310601618009242294634518049626361422603281 := rfl
  have hBridge19 : (q11EdgeS002G026082P06LogP1 * (q11EdgeS002G026082P06LogY ^ 2)) = q11EdgeS002G026082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P06LogY ^ 2) 1 q11EdgeS002G026082P06LogP1 q11EdgeS002G026082P06LogP2 q11EdgeS002G026082P06LogP1_exact hBridge19
theorem q11EdgeS002G026082P06LogP3_exact : (q11EdgeS002G026082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P06LogP3 := by
  have hBridge1 : q11EdgeS002G026082P06LogP3 = N3.frac (785461206302447406264044273240968354414265820655428814756729) (1676233527014884204100011145515060554772010303278680011318716828932627321) := rfl
  have hBridge2 : q11EdgeS002G026082P06LogP2 = N3.frac (8513010325514748131128631059588100056081) (1411095310601618009242294634518049626361422603281) := rfl
  have hBridge3 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt4 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge8 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge10 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge9.trans hBridge8
  have hInt11 : (1411095310601618009242294634518049626361422603281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1676233527014884204100011145515060554772010303278680011318716828932627321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8513010325514748131128631059588100056081 : Int) * (92265975990690892009 : Int) * (1676233527014884204100011145515060554772010303278680011318716828932627321 : Int) = (785461206302447406264044273240968354414265820655428814756729 : Int) * 1411095310601618009242294634518049626361422603281 * 1187895328133593599428841 := rfl
  have hBridge15 : (q11EdgeS002G026082P06LogP2 * (q11EdgeS002G026082P06LogY ^ 2)) = N3.frac (785461206302447406264044273240968354414265820655428814756729) (1676233527014884204100011145515060554772010303278680011318716828932627321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1676233527014884204100011145515060554772010303278680011318716828932627321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1676233527014884204100011145515060554772010303278680011318716828932627321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (785461206302447406264044273240968354414265820655428814756729 : Int) * 1676233527014884204100011145515060554772010303278680011318716828932627321 = (785461206302447406264044273240968354414265820655428814756729 : Int) * 1676233527014884204100011145515060554772010303278680011318716828932627321 := rfl
  have hBridge19 : (q11EdgeS002G026082P06LogP2 * (q11EdgeS002G026082P06LogY ^ 2)) = q11EdgeS002G026082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P06LogY ^ 2) 2 q11EdgeS002G026082P06LogP2 q11EdgeS002G026082P06LogP3 q11EdgeS002G026082P06LogP2_exact hBridge19
theorem q11EdgeS002G026082P06LogP4_exact : (q11EdgeS002G026082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P06LogP4 := by
  have hBridge1 : q11EdgeS002G026082P06LogP4 = N3.frac (72471344802320717935409945865278790405140858289558137216591178515520475345078561) (1991189975601876802868621453857829588490681672301360631701554873193803753353963143974415111964961) := rfl
  have hBridge2 : q11EdgeS002G026082P06LogP3 = N3.frac (785461206302447406264044273240968354414265820655428814756729) (1676233527014884204100011145515060554772010303278680011318716828932627321) := rfl
  have hBridge3 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt4 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge8 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge10 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge9.trans hBridge8
  have hInt11 : (1676233527014884204100011145515060554772010303278680011318716828932627321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1991189975601876802868621453857829588490681672301360631701554873193803753353963143974415111964961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (785461206302447406264044273240968354414265820655428814756729 : Int) * (92265975990690892009 : Int) * (1991189975601876802868621453857829588490681672301360631701554873193803753353963143974415111964961 : Int) = (72471344802320717935409945865278790405140858289558137216591178515520475345078561 : Int) * 1676233527014884204100011145515060554772010303278680011318716828932627321 * 1187895328133593599428841 := rfl
  have hBridge15 : (q11EdgeS002G026082P06LogP3 * (q11EdgeS002G026082P06LogY ^ 2)) = N3.frac (72471344802320717935409945865278790405140858289558137216591178515520475345078561) (1991189975601876802868621453857829588490681672301360631701554873193803753353963143974415111964961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1991189975601876802868621453857829588490681672301360631701554873193803753353963143974415111964961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1991189975601876802868621453857829588490681672301360631701554873193803753353963143974415111964961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72471344802320717935409945865278790405140858289558137216591178515520475345078561 : Int) * 1991189975601876802868621453857829588490681672301360631701554873193803753353963143974415111964961 = (72471344802320717935409945865278790405140858289558137216591178515520475345078561 : Int) * 1991189975601876802868621453857829588490681672301360631701554873193803753353963143974415111964961 := rfl
  have hBridge19 : (q11EdgeS002G026082P06LogP3 * (q11EdgeS002G026082P06LogY ^ 2)) = q11EdgeS002G026082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P06LogY ^ 2) 3 q11EdgeS002G026082P06LogP3 q11EdgeS002G026082P06LogP4 q11EdgeS002G026082P06LogP3_exact hBridge19
theorem q11EdgeS002G026082P06LogP5_exact : (q11EdgeS002G026082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P06LogP5 := by
  have hBridge1 : q11EdgeS002G026082P06LogP5 = N3.frac (6686639359544004530313503504689730359914412510360461247646784231702684367998671052781546685272119049) (2365325269443913678146493236415200458596705712011017943565415522619863921223512510296967315744738258954727252914804840201) := rfl
  have hBridge2 : q11EdgeS002G026082P06LogP4 = N3.frac (72471344802320717935409945865278790405140858289558137216591178515520475345078561) (1991189975601876802868621453857829588490681672301360631701554873193803753353963143974415111964961) := rfl
  have hBridge3 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt4 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge8 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge10 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge9.trans hBridge8
  have hInt11 : (1991189975601876802868621453857829588490681672301360631701554873193803753353963143974415111964961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2365325269443913678146493236415200458596705712011017943565415522619863921223512510296967315744738258954727252914804840201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72471344802320717935409945865278790405140858289558137216591178515520475345078561 : Int) * (92265975990690892009 : Int) * (2365325269443913678146493236415200458596705712011017943565415522619863921223512510296967315744738258954727252914804840201 : Int) = (6686639359544004530313503504689730359914412510360461247646784231702684367998671052781546685272119049 : Int) * 1991189975601876802868621453857829588490681672301360631701554873193803753353963143974415111964961 * 1187895328133593599428841 := rfl
  have hBridge15 : (q11EdgeS002G026082P06LogP4 * (q11EdgeS002G026082P06LogY ^ 2)) = N3.frac (6686639359544004530313503504689730359914412510360461247646784231702684367998671052781546685272119049) (2365325269443913678146493236415200458596705712011017943565415522619863921223512510296967315744738258954727252914804840201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2365325269443913678146493236415200458596705712011017943565415522619863921223512510296967315744738258954727252914804840201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2365325269443913678146493236415200458596705712011017943565415522619863921223512510296967315744738258954727252914804840201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6686639359544004530313503504689730359914412510360461247646784231702684367998671052781546685272119049 : Int) * 2365325269443913678146493236415200458596705712011017943565415522619863921223512510296967315744738258954727252914804840201 = (6686639359544004530313503504689730359914412510360461247646784231702684367998671052781546685272119049 : Int) * 2365325269443913678146493236415200458596705712011017943565415522619863921223512510296967315744738258954727252914804840201 := rfl
  have hBridge19 : (q11EdgeS002G026082P06LogP4 * (q11EdgeS002G026082P06LogY ^ 2)) = q11EdgeS002G026082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P06LogY ^ 2) 4 q11EdgeS002G026082P06LogP4 q11EdgeS002G026082P06LogP5 q11EdgeS002G026082P06LogP4_exact hBridge19
theorem q11EdgeS002G026082P06LogP6_exact : (q11EdgeS002G026082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P06LogP6 := by
  have hBridge1 : q11EdgeS002G026082P06LogP6 = N3.frac (616949306606095845042930772150336911623620871865903505248041310308543805996544296801549706331367810618970578551450779441) (2809758837088758532870520625903731159282368945056717085162004050677814369550960442993645950455384169319145377229816343195230689780309295875637041) := rfl
  have hBridge2 : q11EdgeS002G026082P06LogP5 = N3.frac (6686639359544004530313503504689730359914412510360461247646784231702684367998671052781546685272119049) (2365325269443913678146493236415200458596705712011017943565415522619863921223512510296967315744738258954727252914804840201) := rfl
  have hBridge3 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hInt4 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge8 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge10 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge9.trans hBridge8
  have hInt11 : (2365325269443913678146493236415200458596705712011017943565415522619863921223512510296967315744738258954727252914804840201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2809758837088758532870520625903731159282368945056717085162004050677814369550960442993645950455384169319145377229816343195230689780309295875637041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6686639359544004530313503504689730359914412510360461247646784231702684367998671052781546685272119049 : Int) * (92265975990690892009 : Int) * (2809758837088758532870520625903731159282368945056717085162004050677814369550960442993645950455384169319145377229816343195230689780309295875637041 : Int) = (616949306606095845042930772150336911623620871865903505248041310308543805996544296801549706331367810618970578551450779441 : Int) * 2365325269443913678146493236415200458596705712011017943565415522619863921223512510296967315744738258954727252914804840201 * 1187895328133593599428841 := rfl
  have hBridge15 : (q11EdgeS002G026082P06LogP5 * (q11EdgeS002G026082P06LogY ^ 2)) = N3.frac (616949306606095845042930772150336911623620871865903505248041310308543805996544296801549706331367810618970578551450779441) (2809758837088758532870520625903731159282368945056717085162004050677814369550960442993645950455384169319145377229816343195230689780309295875637041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2809758837088758532870520625903731159282368945056717085162004050677814369550960442993645950455384169319145377229816343195230689780309295875637041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2809758837088758532870520625903731159282368945056717085162004050677814369550960442993645950455384169319145377229816343195230689780309295875637041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (616949306606095845042930772150336911623620871865903505248041310308543805996544296801549706331367810618970578551450779441 : Int) * 2809758837088758532870520625903731159282368945056717085162004050677814369550960442993645950455384169319145377229816343195230689780309295875637041 = (616949306606095845042930772150336911623620871865903505248041310308543805996544296801549706331367810618970578551450779441 : Int) * 2809758837088758532870520625903731159282368945056717085162004050677814369550960442993645950455384169319145377229816343195230689780309295875637041 := rfl
  have hBridge19 : (q11EdgeS002G026082P06LogP5 * (q11EdgeS002G026082P06LogY ^ 2)) = q11EdgeS002G026082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P06LogY ^ 2) 5 q11EdgeS002G026082P06LogP5 q11EdgeS002G026082P06LogP6 q11EdgeS002G026082P06LogP5_exact hBridge19
def q11EdgeS002G026082P06LogPositive : QI := ⟨((371371268523 : Rat) / 549755813888), ((92842817131 : Rat) / 137438953472)⟩
theorem q11EdgeS002G026082P06LogPositive_exact : logPos q11EdgeS002G026082P06LogArgument q11EdgeS002G026082P06LogK = q11EdgeS002G026082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082P06LogArgument q11EdgeS002G026082P06LogK q11EdgeS002G026082P06LogDown q11EdgeS002G026082P06LogUp q11EdgeS002G026082P06LogY q11EdgeS002G026082P06LogH0 q11EdgeS002G026082P06LogP6 q11EdgeS002G026082P06LogPositive
    q11EdgeS002G026082P06LogDown_exact q11EdgeS002G026082P06LogUp_exact q11EdgeS002G026082P06LogY_exact q11EdgeS002G026082P06LogH0_exact q11EdgeS002G026082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P06LogDown = N3.frac (540150295891) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G026082P06LogUp = N3.frac (1080300591783) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082P06LogY = N3.frac (-9605517997) (1089906109779) := rfl
  have hBridge7 : q11EdgeS002G026082P06LogH0 = N3.frac (303557935705835659397821263308137899966217260160171570032663087639451860622519505814528859744440352612858630810740806979364) (303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795) := rfl
  have hBridge8 : q11EdgeS002G026082P06LogP6 = N3.frac (616949306606095845042930772150336911623620871865903505248041310308543805996544296801549706331367810618970578551450779441) (2809758837088758532870520625903731159282368945056717085162004050677814369550960442993645950455384169319145377229816343195230689780309295875637041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (540150295891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540150295890 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1089906109779 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089906109778 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-9605517997 : Int) * 1 < (0 : Int) * 1089906109779 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9605517996 rfl
  have hBridge16 : q11EdgeS002G026082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G026082P06LogY) = N3.frac (9605517997) (1089906109779) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-9605517997) (1089906109779))
  have hInt18 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-9605517997 : Int) * (303557935705835659397821263308137899966217260160171570032663087639451860622519505814528859744440352612858630810740806979364 : Int) * (330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305 : Int) = (-2915831214554573324270134327295594354683285584480559118556491166158343094424746736585003106351110627715839551869349522342584109613908 : Int) * 1089906109779 * 303550076245302255362133298673284058853243899708080636090894992069549203223684105488110805520574743232523330790733287825795 := rfl
  have hBridge22 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogH0) = N3.frac (-2915831214554573324270134327295594354683285584480559118556491166158343094424746736585003106351110627715839551869349522342584109613908) (330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2915831214554573324270134327295594354683285584480559118556491166158343094424746736585003106351110627715839551869349522342584109613908 : Int) * (330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305 : Int) = (-5831662429109146648540268654591188709366571168961118237112982332316686188849493473170006212702221255431679103738699044685168219227816 : Int) * 1 * 330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogH0)) = N3.frac (-5831662429109146648540268654591188709366571168961118237112982332316686188849493473170006212702221255431679103738699044685168219227816) (330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2809758837088758532870520625903731159282368945056717085162004050677814369550960442993645950455384169319145377229816343195230689780309295875637041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3062373323548575834293600633289115803974512542290166710801924078857696627619592767516319154676484733487571185201500578258549439804927676823206256739704723939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9605517997 : Int) * (616949306606095845042930772150336911623620871865903505248041310308543805996544296801549706331367810618970578551450779441 : Int) * (3062373323548575834293600633289115803974512542290166710801924078857696627619592767516319154676484733487571185201500578258549439804927676823206256739704723939 : Int) = (5926117667841524629466794769515167594214088775012767090325444755168179151362682762734995241656018350527009601889462652380203099677 : Int) * 1089906109779 * 2809758837088758532870520625903731159282368945056717085162004050677814369550960442993645950455384169319145377229816343195230689780309295875637041 := rfl
  have hBridge32 : ((-q11EdgeS002G026082P06LogY) * q11EdgeS002G026082P06LogP6) = N3.frac (5926117667841524629466794769515167594214088775012767090325444755168179151362682762734995241656018350527009601889462652380203099677) (3062373323548575834293600633289115803974512542290166710801924078857696627619592767516319154676484733487571185201500578258549439804927676823206256739704723939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1089906109779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-9605517997 : Int) * (-9605517997 : Int) * (1187895328133593599428841 : Int) = (92265975990690892009 : Int) * 1089906109779 * 1089906109779 := rfl
  have hBridge37 : (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) = N3.frac (92265975990690892009) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G026082P06LogY ^ 2) = (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogY) := pow_two q11EdgeS002G026082P06LogY
  have hBridge39 : (q11EdgeS002G026082P06LogY ^ 2) = N3.frac (92265975990690892009) (1187895328133593599428841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1187895328133593599428841 - (92265975990690892009 : Int) * 1) * (1187895328133593599428841 : Int) = (1187803062157602908536832 : Int) * 1 * 1187895328133593599428841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G026082P06LogY ^ 2)) = N3.frac (1187803062157602908536832) (1187895328133593599428841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3062373323548575834293600633289115803974512542290166710801924078857696627619592767516319154676484733487571185201500578258549439804927676823206256739704723939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1187895328133593599428841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3062135463480560406770901535547146979853780731165942544886293006412162304323268838948945779876461699901528932791912975147980531797971406973672289319652425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1187803062157602908536832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5926117667841524629466794769515167594214088775012767090325444755168179151362682762734995241656018350527009601889462652380203099677 : Int) * 1187895328133593599428841 * (3062135463480560406770901535547146979853780731165942544886293006412162304323268838948945779876461699901528932791912975147980531797971406973672289319652425728 : Int) = (5926117667841524629466794769515167594214088775012767090325444755168179151362682762734995241656018350527009601889462652380203099677 : Int) * 3062373323548575834293600633289115803974512542290166710801924078857696627619592767516319154676484733487571185201500578258549439804927676823206256739704723939 * (1187803062157602908536832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G026082P06LogY) * q11EdgeS002G026082P06LogP6) / ((1 : Rat) - (q11EdgeS002G026082P06LogY ^ 2))) = N3.frac (5926117667841524629466794769515167594214088775012767090325444755168179151362682762734995241656018350527009601889462652380203099677) (3062135463480560406770901535547146979853780731165942544886293006412162304323268838948945779876461699901528932791912975147980531797971406973672289319652425728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3062135463480560406770901535547146979853780731165942544886293006412162304323268838948945779876461699901528932791912975147980531797971406973672289319652425728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1531067731740280203385450767773573489926890365582971272443146503206081152161634419474472889938230849950764466395956487573990265898985703486836144659826212864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5926117667841524629466794769515167594214088775012767090325444755168179151362682762734995241656018350527009601889462652380203099677 : Int) * (1531067731740280203385450767773573489926890365582971272443146503206081152161634419474472889938230849950764466395956487573990265898985703486836144659826212864 : Int) = (5926117667841524629466794769515167594214088775012767090325444755168179151362682762734995241656018350527009601889462652380203099677 : Int) * 1 * 3062135463480560406770901535547146979853780731165942544886293006412162304323268838948945779876461699901528932791912975147980531797971406973672289319652425728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G026082P06LogY) * q11EdgeS002G026082P06LogP6) / ((1 : Rat) - (q11EdgeS002G026082P06LogY ^ 2)))) = N3.frac (5926117667841524629466794769515167594214088775012767090325444755168179151362682762734995241656018350527009601889462652380203099677) (1531067731740280203385450767773573489926890365582971272443146503206081152161634419474472889938230849950764466395956487573990265898985703486836144659826212864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G026082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G026082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G026082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G026082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1080300591783 : Int) * 549755813888 - (540150295891 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G026082P06LogUp - q11EdgeS002G026082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1080300591782 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (540150295891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1080300591782 : Int) = (1 : Int) * 1099511627776 * (540150295891 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G026082P06LogUp - q11EdgeS002G026082P06LogDown) / q11EdgeS002G026082P06LogDown) = N3.frac (1) (1080300591782) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1531067731740280203385450767773573489926890365582971272443146503206081152161634419474472889938230849950764466395956487573990265898985703486836144659826212864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5831662429109146648540268654591188709366571168961118237112982332316686188849493473170006212702221255431679103738699044685168219227816 : Int) * 1531067731740280203385450767773573489926890365582971272443146503206081152161634419474472889938230849950764466395956487573990265898985703486836144659826212864 - (5926117667841524629466794769515167594214088775012767090325444755168179151362682762734995241656018350527009601889462652380203099677 : Int) * 330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305) * (589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640 : Int) = (-10390299736147933922663608238422236142836126908347042871985647514155532341515490659729276017505652183270818584445734991929269105370714020065879478708345754013 : Int) * 330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305 * 1531067731740280203385450767773573489926890365582971272443146503206081152161634419474472889938230849950764466395956487573990265898985703486836144659826212864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P06LogY) * q11EdgeS002G026082P06LogP6) / ((1 : Rat) - (q11EdgeS002G026082P06LogY ^ 2))))) = N3.frac (-10390299736147933922663608238422236142836126908347042871985647514155532341515490659729276017505652183270818584445734991929269105370714020065879478708345754013) (589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G026082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (56215388938904559927310804900438861238656310152954477299748554585870861395094800138251501333829772685150558429951023837660432088004064163439933366206464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10390299736147933922663608238422236142836126908347042871985647514155532341515490659729276017505652183270818584445734991929269105370714020065879478708345754013 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640) * (56215388938904559927310804900438861238656310152954477299748554585870861395094800138251501333829772685150558429951023837660432088004064163439933366206464000000000000000000000 : Int) = (37974642147269739293516451353704506926732610900852876342802381296433307781461165431567079016602864303076600151365669611728720954824681006965320948380074393338349106717893363 : Int) * 589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P06LogY) * q11EdgeS002G026082P06LogP6) / ((1 : Rat) - (q11EdgeS002G026082P06LogY ^ 2))))) + ((q11EdgeS002G026082P06LogK : Rat) * L2.lo)) = N3.frac (37974642147269739293516451353704506926732610900852876342802381296433307781461165431567079016602864303076600151365669611728720954824681006965320948380074393338349106717893363) (56215388938904559927310804900438861238656310152954477299748554585870861395094800138251501333829772685150558429951023837660432088004064163439933366206464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1531067731740280203385450767773573489926890365582971272443146503206081152161634419474472889938230849950764466395956487573990265898985703486836144659826212864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5831662429109146648540268654591188709366571168961118237112982332316686188849493473170006212702221255431679103738699044685168219227816 : Int) * 1531067731740280203385450767773573489926890365582971272443146503206081152161634419474472889938230849950764466395956487573990265898985703486836144659826212864 + (5926117667841524629466794769515167594214088775012767090325444755168179151362682762734995241656018350527009601889462652380203099677 : Int) * 330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305) * (589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640 : Int) = (-10390299736147933922663603675311631904862162218915070345306599969307175581684831109136814538007705634005091278499398916795139199573320565179637145951959002723 : Int) * 330841082723636220065757546423435730502954342605497399812667146648915428291754629368942311981023655340761310691983685676970529497949305 * 1531067731740280203385450767773573489926890365582971272443146503206081152161634419474472889938230849950764466395956487573990265898985703486836144659826212864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P06LogY) * q11EdgeS002G026082P06LogP6) / ((1 : Rat) - (q11EdgeS002G026082P06LogY ^ 2))))) = N3.frac (-10390299736147933922663603675311631904862162218915070345306599969307175581684831109136814538007705634005091278499398916795139199573320565179637145951959002723) (589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1080300591782 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10390299736147933922663603675311631904862162218915070345306599969307175581684831109136814538007705634005091278499398916795139199573320565179637145951959002723 : Int) * 1080300591782 + (1 : Int) * 589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640) * (589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640 : Int) = (-10390299735602288496562644377500372654422280658415335868683832316695933883870791649917773534642761628346547058739675819772099816783637860072630849360242159203 : Int) * 589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640 * 1080300591782 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P06LogY) * q11EdgeS002G026082P06LogP6) / ((1 : Rat) - (q11EdgeS002G026082P06LogY ^ 2))))) + ((q11EdgeS002G026082P06LogUp - q11EdgeS002G026082P06LogDown) / q11EdgeS002G026082P06LogDown)) = N3.frac (-10390299735602288496562644377500372654422280658415335868683832316695933883870791649917773534642761628346547058739675819772099816783637860072630849360242159203) (589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G026082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (56215388938904559927310804900438861238656310152954477299748554585870861395094800138251501333829772685150558429951023837660432088004064163439933366206464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10390299735602288496562644377500372654422280658415335868683832316695933883870791649917773534642761628346547058739675819772099816783637860072630849360242159203 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640) * (56215388938904559927310804900438861238656310152954477299748554585870861395094800138251501333829772685150558429951023837660432088004064163439933366206464000000000000000000000 : Int) = (37974642147321776096446370113779300872685717284703406280253140038594967250830606503415551967199208278756183089400898154951931633702465679483978144588953205236812538619256077 : Int) * 589461076720007878303398545592825793621852790749443939890611403734341243582229251497672062626218877231044319562443247715986252371109495842431915694033091952640 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P06LogY) * q11EdgeS002G026082P06LogP6) / ((1 : Rat) - (q11EdgeS002G026082P06LogY ^ 2))))) + ((q11EdgeS002G026082P06LogUp - q11EdgeS002G026082P06LogDown) / q11EdgeS002G026082P06LogDown)) + ((q11EdgeS002G026082P06LogK : Rat) * L2.hi)) = N3.frac (37974642147321776096446370113779300872685717284703406280253140038594967250830606503415551967199208278756183089400898154951931633702465679483978144588953205236812538619256077) (56215388938904559927310804900438861238656310152954477299748554585870861395094800138251501333829772685150558429951023837660432088004064163439933366206464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (56215388938904559927310804900438861238656310152954477299748554585870861395094800138251501333829772685150558429951023837660432088004064163439933366206464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (742742537046 : Int) * 56215388938904559927310804900438861238656310152954477299748554585870861395094800138251501333829772685150558429951023837660432088004064163439933366206464000000000000000000000 ≤ (37974642147269739293516451353704506926732610900852876342802381296433307781461165431567079016602864303076600151365669611728720954824681006965320948380074393338349106717893363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46028232292449095026471903508502289656731032206231189749261963900242445025108932971450307961598898498469465486931308277040215556045122890271594538758573051946468377716850688 rfl
  have hInt115 : (37974642147269739293516451353704506926732610900852876342802381296433307781461165431567079016602864303076600151365669611728720954824681006965320948380074393338349106717893363 : Int) * 1099511627776 < ((742742537046 : Int)+1) * 56215388938904559927310804900438861238656310152954477299748554585870861395094800138251501333829772685150558429951023837660432088004064163439933366206464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10187156646455464900838901391936571581925277946723287550486590685628416369985867166801193372230874186681092943019715560620216531958941273168338827447890948053531622283149311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P06LogY) * q11EdgeS002G026082P06LogP6) / ((1 : Rat) - (q11EdgeS002G026082P06LogY ^ 2))))) + ((q11EdgeS002G026082P06LogK : Rat) * L2.lo))) = N3.frac (742742537046) 1099511627776 := root129_rdn_cert (742742537046 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (56215388938904559927310804900438861238656310152954477299748554585870861395094800138251501333829772685150558429951023837660432088004064163439933366206464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((742742537048 : Int)-1) * 56215388938904559927310804900438861238656310152954477299748554585870861395094800138251501333829772685150558429951023837660432088004064163439933366206464000000000000000000000 < (37974642147321776096446370113779300872685717284703406280253140038594967250830606503415551967199208278756183089400898154951931633702465679483978144588953205236812538619256077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47027913247278437040437389630753596289267972259979920889941893418170148849438795963290601241638717821229585848509831677278829713852926260192219746948553895025112720449994751 rfl
  have hInt119 : (37974642147321776096446370113779300872685717284703406280253140038594967250830606503415551967199208278756183089400898154951931633702465679483978144588953205236812538619256077 : Int) * 1099511627776 ≤ (742742537048 : Int) * 56215388938904559927310804900438861238656310152954477299748554585870861395094800138251501333829772685150558429951023837660432088004064163439933366206464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9187475691626122886873415269685264949388337892974556409806661167700712545656004174960900092191054863920972581441192160381602374151137903247713619257910104974887279550005248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P06LogY) * q11EdgeS002G026082P06LogP6) / ((1 : Rat) - (q11EdgeS002G026082P06LogY ^ 2))))) + ((q11EdgeS002G026082P06LogUp - q11EdgeS002G026082P06LogDown) / q11EdgeS002G026082P06LogDown)) + ((q11EdgeS002G026082P06LogK : Rat) * L2.hi))) = N3.frac (742742537048) 1099511627776 := root129_rup_cert (742742537048 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G026082P06LogPositive.lo = N3.frac (371371268523) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G026082P06LogPositive.hi = N3.frac (92842817131) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (742742537046 : Int) * 549755813888 = (371371268523 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P06LogY) * q11EdgeS002G026082P06LogP6) / ((1 : Rat) - (q11EdgeS002G026082P06LogY ^ 2))))) + ((q11EdgeS002G026082P06LogK : Rat) * L2.lo))) = q11EdgeS002G026082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (742742537048 : Int) * 137438953472 = (92842817131 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G026082P06LogY * q11EdgeS002G026082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P06LogY) * q11EdgeS002G026082P06LogP6) / ((1 : Rat) - (q11EdgeS002G026082P06LogY ^ 2))))) + ((q11EdgeS002G026082P06LogUp - q11EdgeS002G026082P06LogDown) / q11EdgeS002G026082P06LogDown)) + ((q11EdgeS002G026082P06LogK : Rat) * L2.hi))) = q11EdgeS002G026082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G026082P06LogValue : QI := ⟨((371371268523 : Rat) / 549755813888), ((92842817131 : Rat) / 137438953472)⟩
theorem q11EdgeS002G026082P06LogValue_exact : logI q11EdgeS002G026082P06LogArgument = q11EdgeS002G026082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082P06LogArgument q11EdgeS002G026082P06LogK q11EdgeS002G026082P06LogPositive q11EdgeS002G026082P06LogValue q11EdgeS002G026082P06LogK_exact q11EdgeS002G026082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P06LogArgument = N3.frac (49787094366845634523116443967241248664289041) (25336230298277698684051810035956376025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt7 : (0 : Int) * 25336230298277698684051810035956376025000000 < (49787094366845634523116443967241248664289041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49787094366845634523116443967241248664289040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P06LogPositive.lo = N3.frac (371371268523) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G026082P06LogPositive.hi = N3.frac (92842817131) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G026082P06LogValue.lo = N3.frac (371371268523) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G026082P06LogValue.hi = N3.frac (92842817131) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (371371268523 : Int) * 549755813888 = (371371268523 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G026082P06LogPositive.lo = q11EdgeS002G026082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (92842817131 : Int) * 137438953472 = (92842817131 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G026082P06LogPositive.hi = q11EdgeS002G026082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082P06AtanMagnitude : Rat := ((6993455955011769997929 : Rat) / 937373016550000000000)
def q11EdgeS002G026082P06AtanReduced : Rat := ((937373016550000000000 : Rat) / 6993455955011769997929)
def q11EdgeS002G026082P06AtanRatio : Rat := ((-3243963888811769997929 : Rat) / 28911196836597079991716)
def q11EdgeS002G026082P06AtanDown : Rat := ((-61685028745 : Rat) / 549755813888)
def q11EdgeS002G026082P06AtanUp : Rat := ((-123370057489 : Rat) / 1099511627776)
def q11EdgeS002G026082P06AtanIndex : Nat := 1
theorem q11EdgeS002G026082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082P06AtanArgument = q11EdgeS002G026082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082P06AtanArgument = N3.frac (6993455955011769997929) (937373016550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (0 : Int) * 937373016550000000000 ≤ (6993455955011769997929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6993455955011769997929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082P06AtanMagnitude = N3.frac (6993455955011769997929) (937373016550000000000) := rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6993455955011769997929 : Int) * 937373016550000000000 = (6993455955011769997929 : Int) * 937373016550000000000 := rfl
  have hBridge11 : q11EdgeS002G026082P06AtanArgument = q11EdgeS002G026082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082P06AtanMagnitude = q11EdgeS002G026082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G026082P06AtanMagnitude = N3.frac (6993455955011769997929) (937373016550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (1 : Int) * 937373016550000000000 < (6993455955011769997929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6056082938461769997928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6993455955011769997929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6993455955011769997929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 937373016550000000000 * (6993455955011769997929 : Int) = (937373016550000000000 : Int) * 1 * (6993455955011769997929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082P06AtanMagnitude) = N3.frac (937373016550000000000) (6993455955011769997929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082P06AtanReduced = N3.frac (937373016550000000000) (6993455955011769997929) := rfl
  have hInt14 : (6993455955011769997929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6993455955011769997929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (937373016550000000000 : Int) * 6993455955011769997929 = (937373016550000000000 : Int) * 6993455955011769997929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082P06AtanMagnitude) = q11EdgeS002G026082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082P06AtanIndex_exact : atIdx q11EdgeS002G026082P06AtanReduced = q11EdgeS002G026082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G026082P06AtanReduced = N3.frac (937373016550000000000) (6993455955011769997929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6993455955011769997929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6993455955011769997928 rfl
  have hInt12 : (1 : Int) * 6993455955011769997929 ≤ (937373016550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505528177388230002071 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G026082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6993455955011769997929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6993455955011769997928 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (937373016550000000000 : Int) * 8 < (3 : Int) * 6993455955011769997929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13481383732635309993786 rfl
  have hBridge25 : q11EdgeS002G026082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G026082P06AtanIndex]
theorem q11EdgeS002G026082P06AtanRatio_exact : (q11EdgeS002G026082P06AtanReduced - (q11EdgeS002G026082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082P06AtanReduced * ((q11EdgeS002G026082P06AtanIndex : Rat) / 4)) = q11EdgeS002G026082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G026082P06AtanReduced = N3.frac (937373016550000000000) (6993455955011769997929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G026082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G026082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G026082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6993455955011769997929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27973823820047079991716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((937373016550000000000 : Int) * 4 - (1 : Int) * 6993455955011769997929) * (27973823820047079991716 : Int) = (-3243963888811769997929 : Int) * 6993455955011769997929 * 4 := rfl
  have hBridge16 : (q11EdgeS002G026082P06AtanReduced - ((q11EdgeS002G026082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3243963888811769997929) (27973823820047079991716) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6993455955011769997929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6993455955011769997929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (937373016550000000000 : Int) * (1 : Int) * (6993455955011769997929 : Int) = (234343254137500000000 : Int) * 6993455955011769997929 * 4 := rfl
  have hBridge22 : (q11EdgeS002G026082P06AtanReduced * ((q11EdgeS002G026082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (234343254137500000000) (6993455955011769997929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6993455955011769997929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6993455955011769997929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6993455955011769997929 + (234343254137500000000 : Int) * 1) * (6993455955011769997929 : Int) = (7227799209149269997929 : Int) * 1 * 6993455955011769997929 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082P06AtanReduced * ((q11EdgeS002G026082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7227799209149269997929) (6993455955011769997929) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27973823820047079991716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6993455955011769997929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28911196836597079991716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7227799209149269997929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3243963888811769997929 : Int) * 6993455955011769997929 * (28911196836597079991716 : Int) = (-3243963888811769997929 : Int) * 27973823820047079991716 * (7227799209149269997929 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P06AtanReduced - ((q11EdgeS002G026082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P06AtanReduced * ((q11EdgeS002G026082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3243963888811769997929) (28911196836597079991716) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082P06AtanRatio = N3.frac (-3243963888811769997929) (28911196836597079991716) := rfl
  have hInt35 : (28911196836597079991716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28911196836597079991716 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3243963888811769997929 : Int) * 28911196836597079991716 = (-3243963888811769997929 : Int) * 28911196836597079991716 := rfl
  have hBridge38 : ((q11EdgeS002G026082P06AtanReduced - ((q11EdgeS002G026082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P06AtanReduced * ((q11EdgeS002G026082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082P06AtanDown_exact : rdn q11EdgeS002G026082P06AtanRatio = q11EdgeS002G026082P06AtanDown := by
  have hBridge1 : q11EdgeS002G026082P06AtanRatio = N3.frac (-3243963888811769997929) (28911196836597079991716) := rfl
  have hInt2 : 0 < (28911196836597079991716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-123370057490 : Int) * 28911196836597079991716 ≤ (-3243963888811769997929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1695589653496704876936 rfl
  have hInt4 : (-3243963888811769997929 : Int) * 1099511627776 < ((-123370057490 : Int)+1) * 28911196836597079991716 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27215607183100375114779 rfl
  have hBridge5 : (rdn q11EdgeS002G026082P06AtanRatio) = N3.frac (-123370057490) 1099511627776 := root129_rdn_cert (-123370057490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123370057490 : Int) * 549755813888 = (-61685028745 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082P06AtanRatio) = q11EdgeS002G026082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082P06AtanUp_exact : rup q11EdgeS002G026082P06AtanRatio = q11EdgeS002G026082P06AtanUp := by
  have hBridge1 : q11EdgeS002G026082P06AtanRatio = N3.frac (-3243963888811769997929) (28911196836597079991716) := rfl
  have hInt2 : 0 < (28911196836597079991716 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-123370057489 : Int)-1) * 28911196836597079991716 < (-3243963888811769997929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1695589653496704876935 rfl
  have hInt4 : (-3243963888811769997929 : Int) * 1099511627776 ≤ (-123370057489 : Int) * 28911196836597079991716 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27215607183100375114780 rfl
  have hBridge5 : (rup q11EdgeS002G026082P06AtanRatio) = N3.frac (-123370057489) 1099511627776 := root129_rup_cert (-123370057489 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P06AtanUp = N3.frac (-123370057489) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123370057489 : Int) * 1099511627776 = (-123370057489 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082P06AtanRatio) = q11EdgeS002G026082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082P06AtanH0 : Rat := ((1740278865675814337082324845240138345367459096576980632773010851528601360151206702157754785328689387604982658990274853457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS002G026082P06AtanH1 : Rat := ((1912964869049636331610070907740344662903141473704152928739855447616373622640084576704422132980991 : Rat) / (693 * 2 ^ 312))
def q11EdgeS002G026082P06AtanH2 : Rat := ((18961262411513729832410470855621461789548169753666072025263774331604043637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G026082P06AtanH3 : Rat := ((8955403238885542019862622916679464967205889351839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G026082P06AtanH4 : Rat := ((3290300618998786943966759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G026082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P06AtanP1 : Rat := ((3805042771271476275025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G026082P06AtanP2 : Rat := ((14478350491205316116637467556451449438750625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G026082P06AtanP3 : Rat := ((55090742876495615826239986995244960219964801328876021564890640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G026082P06AtanP4 : Rat := ((209622632946185218477298738037641916580333181358811248312104671820193254313360937890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G026082P06AtanP5 : Rat := ((797623084186776069147264395173484964497174118248807335792157678958594249071664756691126386428762255869140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G026082P06AtanP6 : Rat := ((3034989950684152439473572469896467421207671315380460734188744226483287180043440431331406948950194264031694946883342115722900390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G026082P06AtanH6_exact : hsum (-q11EdgeS002G026082P06AtanDown ^ 2) 6 0 = q11EdgeS002G026082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61685028745 : Int) * (-61685028745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06AtanDown ^ 2) = (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) := pow_two q11EdgeS002G026082P06AtanDown
  have hBridge8 : (q11EdgeS002G026082P06AtanDown ^ 2) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P06AtanDown ^ 2)) = N3.frac (-3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082P06AtanH5_exact : hsum (-q11EdgeS002G026082P06AtanDown ^ 2) 5 1 = q11EdgeS002G026082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61685028745 : Int) * (-61685028745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06AtanDown ^ 2) = (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) := pow_two q11EdgeS002G026082P06AtanDown
  have hBridge8 : (q11EdgeS002G026082P06AtanDown ^ 2) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P06AtanDown ^ 2)) = N3.frac (-3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3805042771271476275025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH6)) = q11EdgeS002G026082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P06AtanDown ^ 2) 5 0 q11EdgeS002G026082P06AtanH6 q11EdgeS002G026082P06AtanH5 q11EdgeS002G026082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e595da6b2cef0def : q11EdgeS002G026082P06AtanH4 = N3.frac (3290300618998786943966759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanH4_exact : hsum (-q11EdgeS002G026082P06AtanDown ^ 2) 4 2 = q11EdgeS002G026082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61685028745 : Int) * (-61685028745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06AtanDown ^ 2) = (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) := pow_two q11EdgeS002G026082P06AtanDown
  have hBridge8 : (q11EdgeS002G026082P06AtanDown ^ 2) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P06AtanDown ^ 2)) = N3.frac (-3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P06AtanH4 = N3.frac (3290300618998786943966759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e595da6b2cef0def
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3805042771271476275025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3805042771271476275025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH5) = N3.frac (-3805042771271476275025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3805042771271476275025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3290300618998786943966759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH5)) = N3.frac (3290300618998786943966759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3290300618998786943966759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3290300618998786943966759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH5)) = q11EdgeS002G026082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P06AtanDown ^ 2) 4 1 q11EdgeS002G026082P06AtanH5 q11EdgeS002G026082P06AtanH4 q11EdgeS002G026082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bc6d5b3798c8f53a : q11EdgeS002G026082P06AtanH3 = N3.frac (8955403238885542019862622916679464967205889351839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanH3_exact : hsum (-q11EdgeS002G026082P06AtanDown ^ 2) 3 3 = q11EdgeS002G026082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61685028745 : Int) * (-61685028745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06AtanDown ^ 2) = (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) := pow_two q11EdgeS002G026082P06AtanDown
  have hBridge8 : (q11EdgeS002G026082P06AtanDown ^ 2) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P06AtanDown ^ 2)) = N3.frac (-3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P06AtanH3 = N3.frac (8955403238885542019862622916679464967205889351839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc6d5b3798c8f53a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P06AtanH4 = N3.frac (3290300618998786943966759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e595da6b2cef0def
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3805042771271476275025 : Int) * (3290300618998786943966759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-12519734585631398074668140821790888130741893975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH4) = N3.frac (-12519734585631398074668140821790888130741893975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-12519734585631398074668140821790888130741893975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8955403238885542019862622916679464967205889351839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH4)) = N3.frac (8955403238885542019862622916679464967205889351839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8955403238885542019862622916679464967205889351839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8955403238885542019862622916679464967205889351839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH4)) = q11EdgeS002G026082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P06AtanDown ^ 2) 3 2 q11EdgeS002G026082P06AtanH4 q11EdgeS002G026082P06AtanH3 q11EdgeS002G026082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bc25c8496395613d : q11EdgeS002G026082P06AtanH2 = N3.frac (18961262411513729832410470855621461789548169753666072025263774331604043637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanH2_exact : hsum (-q11EdgeS002G026082P06AtanDown ^ 2) 2 4 = q11EdgeS002G026082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61685028745 : Int) * (-61685028745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06AtanDown ^ 2) = (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) := pow_two q11EdgeS002G026082P06AtanDown
  have hBridge8 : (q11EdgeS002G026082P06AtanDown ^ 2) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P06AtanDown ^ 2)) = N3.frac (-3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P06AtanH2 = N3.frac (18961262411513729832410470855621461789548169753666072025263774331604043637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bc25c8496395613d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P06AtanH3 = N3.frac (8955403238885542019862622916679464967205889351839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc6d5b3798c8f53a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3805042771271476275025 : Int) * (8955403238885542019862622916679464967205889351839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-34075692357942597271734478922090552929260863438047901129348563353520975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH3) = N3.frac (-34075692357942597271734478922090552929260863438047901129348563353520975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-34075692357942597271734478922090552929260863438047901129348563353520975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18961262411513729832410470855621461789548169753666072025263774331604043637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH3)) = N3.frac (18961262411513729832410470855621461789548169753666072025263774331604043637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18961262411513729832410470855621461789548169753666072025263774331604043637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18961262411513729832410470855621461789548169753666072025263774331604043637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH3)) = q11EdgeS002G026082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P06AtanDown ^ 2) 2 3 q11EdgeS002G026082P06AtanH3 q11EdgeS002G026082P06AtanH2 q11EdgeS002G026082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4b0f5a20ffdd8775 : q11EdgeS002G026082P06AtanH1 = N3.frac (1912964869049636331610070907740344662903141473704152928739855447616373622640084576704422132980991) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanH1_exact : hsum (-q11EdgeS002G026082P06AtanDown ^ 2) 1 5 = q11EdgeS002G026082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61685028745 : Int) * (-61685028745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06AtanDown ^ 2) = (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) := pow_two q11EdgeS002G026082P06AtanDown
  have hBridge8 : (q11EdgeS002G026082P06AtanDown ^ 2) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P06AtanDown ^ 2)) = N3.frac (-3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P06AtanH1 = N3.frac (1912964869049636331610070907740344662903141473704152928739855447616373622640084576704422132980991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4b0f5a20ffdd8775
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P06AtanH2 = N3.frac (18961262411513729832410470855621461789548169753666072025263774331604043637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bc25c8496395613d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3805042771271476275025 : Int) * (18961262411513729832410470855621461789548169753666072025263774331604043637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-14429682894622375551061959936087128007892685141107969142045378191957458044790294605360062653185 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH2) = N3.frac (-14429682894622375551061959936087128007892685141107969142045378191957458044790294605360062653185) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-14429682894622375551061959936087128007892685141107969142045378191957458044790294605360062653185 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1912964869049636331610070907740344662903141473704152928739855447616373622640084576704422132980991 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH2)) = N3.frac (1912964869049636331610070907740344662903141473704152928739855447616373622640084576704422132980991) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1912964869049636331610070907740344662903141473704152928739855447616373622640084576704422132980991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1912964869049636331610070907740344662903141473704152928739855447616373622640084576704422132980991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH2)) = q11EdgeS002G026082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P06AtanDown ^ 2) 1 4 q11EdgeS002G026082P06AtanH2 q11EdgeS002G026082P06AtanH1 q11EdgeS002G026082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7384afa964478e0b : q11EdgeS002G026082P06AtanH0 = N3.frac (1740278865675814337082324845240138345367459096576980632773010851528601360151206702157754785328689387604982658990274853457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanH0_exact : hsum (-q11EdgeS002G026082P06AtanDown ^ 2) 0 6 = q11EdgeS002G026082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-61685028745 : Int) * (-61685028745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P06AtanDown ^ 2) = (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) := pow_two q11EdgeS002G026082P06AtanDown
  have hBridge8 : (q11EdgeS002G026082P06AtanDown ^ 2) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P06AtanDown ^ 2)) = N3.frac (-3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P06AtanH0 = N3.frac (1740278865675814337082324845240138345367459096576980632773010851528601360151206702157754785328689387604982658990274853457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7384afa964478e0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P06AtanH1 = N3.frac (1912964869049636331610070907740344662903141473704152928739855447616373622640084576704422132980991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4b0f5a20ffdd8775
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3805042771271476275025 : Int) * (1912964869049636331610070907740344662903141473704152928739855447616373622640084576704422132980991 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-7278913146673604940675141281431214115437499546702857843831857536504891858237582879690751607966390896072905635813049775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH1) = N3.frac (-7278913146673604940675141281431214115437499546702857843831857536504891858237582879690751607966390896072905635813049775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-7278913146673604940675141281431214115437499546702857843831857536504891858237582879690751607966390896072905635813049775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1740278865675814337082324845240138345367459096576980632773010851528601360151206702157754785328689387604982658990274853457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH1)) = N3.frac (1740278865675814337082324845240138345367459096576980632773010851528601360151206702157754785328689387604982658990274853457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1740278865675814337082324845240138345367459096576980632773010851528601360151206702157754785328689387604982658990274853457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1740278865675814337082324845240138345367459096576980632773010851528601360151206702157754785328689387604982658990274853457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P06AtanDown ^ 2)) * q11EdgeS002G026082P06AtanH1)) = q11EdgeS002G026082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P06AtanDown ^ 2) 0 5 q11EdgeS002G026082P06AtanH1 q11EdgeS002G026082P06AtanH0 q11EdgeS002G026082P06AtanH1_exact hBridge33
theorem q11EdgeS002G026082P06AtanP0_exact : (q11EdgeS002G026082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G026082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bc6b211d4a07d0e4 : q11EdgeS002G026082P06AtanP1 = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanP1_exact : (q11EdgeS002G026082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G026082P06AtanP1 = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bc6b211d4a07d0e4
  have hBridge2 : q11EdgeS002G026082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61685028745 : Int) * (-61685028745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P06AtanDown ^ 2) = (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) := pow_two q11EdgeS002G026082P06AtanDown
  have hBridge10 : (q11EdgeS002G026082P06AtanDown ^ 2) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3805042771271476275025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P06AtanP0 * (q11EdgeS002G026082P06AtanDown ^ 2)) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3805042771271476275025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3805042771271476275025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P06AtanP0 * (q11EdgeS002G026082P06AtanDown ^ 2)) = q11EdgeS002G026082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P06AtanDown ^ 2) 0 q11EdgeS002G026082P06AtanP0 q11EdgeS002G026082P06AtanP1 q11EdgeS002G026082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ee0291fa7806d41f : q11EdgeS002G026082P06AtanP2 = N3.frac (14478350491205316116637467556451449438750625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanP2_exact : (q11EdgeS002G026082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G026082P06AtanP2 = N3.frac (14478350491205316116637467556451449438750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee0291fa7806d41f
  have hBridge2 : q11EdgeS002G026082P06AtanP1 = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bc6b211d4a07d0e4
  have hBridge3 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61685028745 : Int) * (-61685028745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P06AtanDown ^ 2) = (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) := pow_two q11EdgeS002G026082P06AtanDown
  have hBridge10 : (q11EdgeS002G026082P06AtanDown ^ 2) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3805042771271476275025 : Int) * (3805042771271476275025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (14478350491205316116637467556451449438750625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P06AtanP1 * (q11EdgeS002G026082P06AtanDown ^ 2)) = N3.frac (14478350491205316116637467556451449438750625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14478350491205316116637467556451449438750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (14478350491205316116637467556451449438750625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P06AtanP1 * (q11EdgeS002G026082P06AtanDown ^ 2)) = q11EdgeS002G026082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P06AtanDown ^ 2) 1 q11EdgeS002G026082P06AtanP1 q11EdgeS002G026082P06AtanP2 q11EdgeS002G026082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1600b5e57b409174 : q11EdgeS002G026082P06AtanP3 = N3.frac (55090742876495615826239986995244960219964801328876021564890640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanP3_exact : (q11EdgeS002G026082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G026082P06AtanP3 = N3.frac (55090742876495615826239986995244960219964801328876021564890640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1600b5e57b409174
  have hBridge2 : q11EdgeS002G026082P06AtanP2 = N3.frac (14478350491205316116637467556451449438750625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ee0291fa7806d41f
  have hBridge3 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61685028745 : Int) * (-61685028745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P06AtanDown ^ 2) = (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) := pow_two q11EdgeS002G026082P06AtanDown
  have hBridge10 : (q11EdgeS002G026082P06AtanDown ^ 2) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14478350491205316116637467556451449438750625 : Int) * (3805042771271476275025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (55090742876495615826239986995244960219964801328876021564890640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P06AtanP2 * (q11EdgeS002G026082P06AtanDown ^ 2)) = N3.frac (55090742876495615826239986995244960219964801328876021564890640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55090742876495615826239986995244960219964801328876021564890640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (55090742876495615826239986995244960219964801328876021564890640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P06AtanP2 * (q11EdgeS002G026082P06AtanDown ^ 2)) = q11EdgeS002G026082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P06AtanDown ^ 2) 2 q11EdgeS002G026082P06AtanP2 q11EdgeS002G026082P06AtanP3 q11EdgeS002G026082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_97c09d0ef51506fd : q11EdgeS002G026082P06AtanP4 = N3.frac (209622632946185218477298738037641916580333181358811248312104671820193254313360937890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanP4_exact : (q11EdgeS002G026082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G026082P06AtanP4 = N3.frac (209622632946185218477298738037641916580333181358811248312104671820193254313360937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97c09d0ef51506fd
  have hBridge2 : q11EdgeS002G026082P06AtanP3 = N3.frac (55090742876495615826239986995244960219964801328876021564890640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1600b5e57b409174
  have hBridge3 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61685028745 : Int) * (-61685028745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P06AtanDown ^ 2) = (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) := pow_two q11EdgeS002G026082P06AtanDown
  have hBridge10 : (q11EdgeS002G026082P06AtanDown ^ 2) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55090742876495615826239986995244960219964801328876021564890640625 : Int) * (3805042771271476275025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (209622632946185218477298738037641916580333181358811248312104671820193254313360937890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P06AtanP3 * (q11EdgeS002G026082P06AtanDown ^ 2)) = N3.frac (209622632946185218477298738037641916580333181358811248312104671820193254313360937890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209622632946185218477298738037641916580333181358811248312104671820193254313360937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (209622632946185218477298738037641916580333181358811248312104671820193254313360937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P06AtanP3 * (q11EdgeS002G026082P06AtanDown ^ 2)) = q11EdgeS002G026082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P06AtanDown ^ 2) 3 q11EdgeS002G026082P06AtanP3 q11EdgeS002G026082P06AtanP4 q11EdgeS002G026082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c1879481b06d280a : q11EdgeS002G026082P06AtanP5 = N3.frac (797623084186776069147264395173484964497174118248807335792157678958594249071664756691126386428762255869140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanP5_exact : (q11EdgeS002G026082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G026082P06AtanP5 = N3.frac (797623084186776069147264395173484964497174118248807335792157678958594249071664756691126386428762255869140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c1879481b06d280a
  have hBridge2 : q11EdgeS002G026082P06AtanP4 = N3.frac (209622632946185218477298738037641916580333181358811248312104671820193254313360937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_97c09d0ef51506fd
  have hBridge3 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61685028745 : Int) * (-61685028745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P06AtanDown ^ 2) = (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) := pow_two q11EdgeS002G026082P06AtanDown
  have hBridge10 : (q11EdgeS002G026082P06AtanDown ^ 2) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (209622632946185218477298738037641916580333181358811248312104671820193254313360937890625 : Int) * (3805042771271476275025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (797623084186776069147264395173484964497174118248807335792157678958594249071664756691126386428762255869140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P06AtanP4 * (q11EdgeS002G026082P06AtanDown ^ 2)) = N3.frac (797623084186776069147264395173484964497174118248807335792157678958594249071664756691126386428762255869140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (797623084186776069147264395173484964497174118248807335792157678958594249071664756691126386428762255869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (797623084186776069147264395173484964497174118248807335792157678958594249071664756691126386428762255869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P06AtanP4 * (q11EdgeS002G026082P06AtanDown ^ 2)) = q11EdgeS002G026082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P06AtanDown ^ 2) 4 q11EdgeS002G026082P06AtanP4 q11EdgeS002G026082P06AtanP5 q11EdgeS002G026082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_46c09c8fde7a5460 : q11EdgeS002G026082P06AtanP6 = N3.frac (3034989950684152439473572469896467421207671315380460734188744226483287180043440431331406948950194264031694946883342115722900390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanP6_exact : (q11EdgeS002G026082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G026082P06AtanP6 = N3.frac (3034989950684152439473572469896467421207671315380460734188744226483287180043440431331406948950194264031694946883342115722900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_46c09c8fde7a5460
  have hBridge2 : q11EdgeS002G026082P06AtanP5 = N3.frac (797623084186776069147264395173484964497174118248807335792157678958594249071664756691126386428762255869140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c1879481b06d280a
  have hBridge3 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-61685028745 : Int) * (-61685028745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3805042771271476275025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P06AtanDown ^ 2) = (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanDown) := pow_two q11EdgeS002G026082P06AtanDown
  have hBridge10 : (q11EdgeS002G026082P06AtanDown ^ 2) = N3.frac (3805042771271476275025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (797623084186776069147264395173484964497174118248807335792157678958594249071664756691126386428762255869140625 : Int) * (3805042771271476275025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (3034989950684152439473572469896467421207671315380460734188744226483287180043440431331406948950194264031694946883342115722900390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P06AtanP5 * (q11EdgeS002G026082P06AtanDown ^ 2)) = N3.frac (3034989950684152439473572469896467421207671315380460734188744226483287180043440431331406948950194264031694946883342115722900390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3034989950684152439473572469896467421207671315380460734188744226483287180043440431331406948950194264031694946883342115722900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (3034989950684152439473572469896467421207671315380460734188744226483287180043440431331406948950194264031694946883342115722900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P06AtanP5 * (q11EdgeS002G026082P06AtanDown ^ 2)) = q11EdgeS002G026082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P06AtanDown ^ 2) 5 q11EdgeS002G026082P06AtanP5 q11EdgeS002G026082P06AtanP6 q11EdgeS002G026082P06AtanP5_exact hBridge19
def q11EdgeS002G026082P06AtanSeries : QI := ⟨((-421775774515882385827968690630846223421507535538471439617452234048278867635199518785164694917474391393581339463510576510100834989362790645281163420404748605 : Rat) / (9009 * 2 ^ 507)), ((-421775774512189822951732131892802601163276212294903961903151126880212720258139036451378528325006442304462953177794061369969384791251899778718269218460856003 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS002G026082P06AtanShifted : QI := ⟨((239824930079325488957180499479361455842539846158932183033466011472524657488498592505672663397390318873764906364293834230461311860920792067300235379903105606777590486502047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((239824930081086240149171348302239781227447674820907927733637938726926556765854242048095793600471085376976829788408117411358628202922239348456649410733819960119867916318049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G026082P06AtanPositive : QI := ⟨((2587491107328642388997919548653985616346945979223516700914772989821976904438332971405103174624612819833799149947657934152390055324877088704168322754624449588645381074422431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2587491107330403140198910023937598909415859186907318568894461435689904795747077467363291096506102312247943501430171897067104613530069816710337565845581470553931456326825313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS002G026082P06AtanValue : QI := ⟨((1580608135063 : Rat) / 1099511627776), ((1580608135065 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c02578dd6ac56f59 : q11EdgeS002G026082P06AtanSeries.lo = N3.frac (-421775774515882385827968690630846223421507535538471439617452234048278867635199518785164694917474391393581339463510576510100834989362790645281163420404748605) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_577eb9737c989633 : q11EdgeS002G026082P06AtanSeries.hi = N3.frac (-421775774512189822951732131892802601163276212294903961903151126880212720258139036451378528325006442304462953177794061369969384791251899778718269218460856003) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanSeries_exact : atser q11EdgeS002G026082P06AtanRatio = q11EdgeS002G026082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082P06AtanRatio q11EdgeS002G026082P06AtanDown q11EdgeS002G026082P06AtanUp q11EdgeS002G026082P06AtanH0 q11EdgeS002G026082P06AtanP6 q11EdgeS002G026082P06AtanSeries
    q11EdgeS002G026082P06AtanDown_exact q11EdgeS002G026082P06AtanUp_exact q11EdgeS002G026082P06AtanH0_exact q11EdgeS002G026082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P06AtanDown = N3.frac (-61685028745) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G026082P06AtanUp = N3.frac (-123370057489) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G026082P06AtanH0 = N3.frac (1740278865675814337082324845240138345367459096576980632773010851528601360151206702157754785328689387604982658990274853457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7384afa964478e0b
  have hBridge7 : q11EdgeS002G026082P06AtanP6 = N3.frac (3034989950684152439473572469896467421207671315380460734188744226483287180043440431331406948950194264031694946883342115722900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_46c09c8fde7a5460
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-61685028745 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61685028744 rfl
  have hBridge11 : q11EdgeS002G026082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-61685028745 : Int) * (1740278865675814337082324845240138345367459096576980632773010851528601360151206702157754785328689387604982658990274853457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-107349151853528601234206327510065610261768451959962781437911463436738702090573282969037757457661509147589802025041637010945707621465 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanH0) = N3.frac (-107349151853528601234206327510065610261768451959962781437911463436738702090573282969037757457661509147589802025041637010945707621465) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G026082P06AtanDown) = N3.frac (61685028745) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-61685028745) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (61685028745 : Int) * (3034989950684152439473572469896467421207671315380460734188744226483287180043440431331406948950194264031694946883342115722900390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (187213442348738075644889190473404240051151227703755680999776491866074359963069613355373036267285480750129222389570206570036227050474853515625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G026082P06AtanDown) * q11EdgeS002G026082P06AtanP6) = N3.frac (187213442348738075644889190473404240051151227703755680999776491866074359963069613355373036267285480750129222389570206570036227050474853515625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (187213442348738075644889190473404240051151227703755680999776491866074359963069613355373036267285480750129222389570206570036227050474853515625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (187213442348738075644889190473404240051151227703755680999776491866074359963069613355373036267285480750129222389570206570036227050474853515625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G026082P06AtanDown) * q11EdgeS002G026082P06AtanP6) / (13 : Rat)) = N3.frac (187213442348738075644889190473404240051151227703755680999776491866074359963069613355373036267285480750129222389570206570036227050474853515625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-107349151853528601234206327510065610261768451959962781437911463436738702090573282969037757457661509147589802025041637010945707621465 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (187213442348738075644889190473404240051151227703755680999776491866074359963069613355373036267285480750129222389570206570036227050474853515625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-421775774515882385827968690630846223421507535538471439617452234048278867635199518785164694917474391393581339463510576510100834989362790645281163420404748605 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanH0) - (((-q11EdgeS002G026082P06AtanDown) * q11EdgeS002G026082P06AtanP6) / (13 : Rat))) = N3.frac (-421775774515882385827968690630846223421507535538471439617452234048278867635199518785164694917474391393581339463510576510100834989362790645281163420404748605) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-107349151853528601234206327510065610261768451959962781437911463436738702090573282969037757457661509147589802025041637010945707621465 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (187213442348738075644889190473404240051151227703755680999776491866074359963069613355373036267285480750129222389570206570036227050474853515625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-421775774515622907996873339658002407003511397261760544015854828674413177417473139722255880433363844365314881787190897407868890683056720434589205273432092355 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanH0) + (((-q11EdgeS002G026082P06AtanDown) * q11EdgeS002G026082P06AtanP6) / (13 : Rat))) = N3.frac (-421775774515622907996873339658002407003511397261760544015854828674413177417473139722255880433363844365314881787190897407868890683056720434589205273432092355) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-123370057489 : Int) * 549755813888 - (-61685028745 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G026082P06AtanUp - q11EdgeS002G026082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-421775774515622907996873339658002407003511397261760544015854828674413177417473139722255880433363844365314881787190897407868890683056720434589205273432092355 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-421775774512189822951732131892802601163276212294903961903151126880212720258139036451378528325006442304462953177794061369969384791251899778718269218460856003 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanH0) + (((-q11EdgeS002G026082P06AtanDown) * q11EdgeS002G026082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P06AtanUp - q11EdgeS002G026082P06AtanDown)) = N3.frac (-421775774512189822951732131892802601163276212294903961903151126880212720258139036451378528325006442304462953177794061369969384791251899778718269218460856003) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G026082P06AtanSeries.lo = N3.frac (-421775774515882385827968690630846223421507535538471439617452234048278867635199518785164694917474391393581339463510576510100834989362790645281163420404748605) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c02578dd6ac56f59
  have hBridge53 : q11EdgeS002G026082P06AtanSeries.hi = N3.frac (-421775774512189822951732131892802601163276212294903961903151126880212720258139036451378528325006442304462953177794061369969384791251899778718269218460856003) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_577eb9737c989633
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-421775774515882385827968690630846223421507535538471439617452234048278867635199518785164694917474391393581339463510576510100834989362790645281163420404748605 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-421775774515882385827968690630846223421507535538471439617452234048278867635199518785164694917474391393581339463510576510100834989362790645281163420404748605 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanH0) - (((-q11EdgeS002G026082P06AtanDown) * q11EdgeS002G026082P06AtanP6) / (13 : Rat))) = q11EdgeS002G026082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-421775774512189822951732131892802601163276212294903961903151126880212720258139036451378528325006442304462953177794061369969384791251899778718269218460856003 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-421775774512189822951732131892802601163276212294903961903151126880212720258139036451378528325006442304462953177794061369969384791251899778718269218460856003 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G026082P06AtanDown * q11EdgeS002G026082P06AtanH0) + (((-q11EdgeS002G026082P06AtanDown) * q11EdgeS002G026082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P06AtanUp - q11EdgeS002G026082P06AtanDown)) = q11EdgeS002G026082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4cadec4af0aa61c2 : q11EdgeS002G026082P06AtanShifted.lo = N3.frac (239824930079325488957180499479361455842539846158932183033466011472524657488498592505672663397390318873764906364293834230461311860920792067300235379903105606777590486502047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04f481c0cd63d05f : q11EdgeS002G026082P06AtanShifted.hi = N3.frac (239824930081086240149171348302239781227447674820907927733637938726926556765854242048095793600471085376976829788408117411358628202922239348456649410733819960119867916318049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanShifted_exact : atanS q11EdgeS002G026082P06AtanReduced = q11EdgeS002G026082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082P06AtanReduced q11EdgeS002G026082P06AtanRatio q11EdgeS002G026082P06AtanIndex q11EdgeS002G026082P06AtanSeries q11EdgeS002G026082P06AtanShifted
    q11EdgeS002G026082P06AtanIndex_exact q11EdgeS002G026082P06AtanRatio_exact q11EdgeS002G026082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G026082P06AtanSeries.lo = N3.frac (-421775774515882385827968690630846223421507535538471439617452234048278867635199518785164694917474391393581339463510576510100834989362790645281163420404748605) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c02578dd6ac56f59
  have hBridge9 : q11EdgeS002G026082P06AtanSeries.hi = N3.frac (-421775774512189822951732131892802601163276212294903961903151126880212720258139036451378528325006442304462953177794061369969384791251899778718269218460856003) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_577eb9737c989633
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-421775774515882385827968690630846223421507535538471439617452234048278867635199518785164694917474391393581339463510576510100834989362790645281163420404748605 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (239824930079325488957180499479361455842539846158932183033466011472524657488498592505672663397390318873764906364293834230461311860920792067300235379903105606777590486502047 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G026082P06AtanSeries.lo) = N3.frac (239824930079325488957180499479361455842539846158932183033466011472524657488498592505672663397390318873764906364293834230461311860920792067300235379903105606777590486502047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-421775774512189822951732131892802601163276212294903961903151126880212720258139036451378528325006442304462953177794061369969384791251899778718269218460856003 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (239824930081086240149171348302239781227447674820907927733637938726926556765854242048095793600471085376976829788408117411358628202922239348456649410733819960119867916318049 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G026082P06AtanSeries.hi) = N3.frac (239824930081086240149171348302239781227447674820907927733637938726926556765854242048095793600471085376976829788408117411358628202922239348456649410733819960119867916318049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G026082P06AtanShifted.lo = N3.frac (239824930079325488957180499479361455842539846158932183033466011472524657488498592505672663397390318873764906364293834230461311860920792067300235379903105606777590486502047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4cadec4af0aa61c2
  have hBridge21 : q11EdgeS002G026082P06AtanShifted.hi = N3.frac (239824930081086240149171348302239781227447674820907927733637938726926556765854242048095793600471085376976829788408117411358628202922239348456649410733819960119867916318049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04f481c0cd63d05f
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (239824930079325488957180499479361455842539846158932183033466011472524657488498592505672663397390318873764906364293834230461311860920792067300235379903105606777590486502047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (239824930079325488957180499479361455842539846158932183033466011472524657488498592505672663397390318873764906364293834230461311860920792067300235379903105606777590486502047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G026082P06AtanSeries.lo) = q11EdgeS002G026082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (239824930081086240149171348302239781227447674820907927733637938726926556765854242048095793600471085376976829788408117411358628202922239348456649410733819960119867916318049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (239824930081086240149171348302239781227447674820907927733637938726926556765854242048095793600471085376976829788408117411358628202922239348456649410733819960119867916318049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G026082P06AtanSeries.hi) = q11EdgeS002G026082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G026082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_90c16a1a3f92e54f : q11EdgeS002G026082P06AtanPositive.lo = N3.frac (2587491107328642388997919548653985616346945979223516700914772989821976904438332971405103174624612819833799149947657934152390055324877088704168322754624449588645381074422431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ddcf4335870b7966 : q11EdgeS002G026082P06AtanPositive.hi = N3.frac (2587491107330403140198910023937598909415859186907318568894461435689904795747077467363291096506102312247943501430171897067104613530069816710337565845581470553931456326825313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G026082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P06AtanPositive_exact : atanP q11EdgeS002G026082P06AtanMagnitude = q11EdgeS002G026082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082P06AtanMagnitude q11EdgeS002G026082P06AtanReduced q11EdgeS002G026082P06AtanShifted q11EdgeS002G026082P06AtanPositive
    q11EdgeS002G026082P06AtanReduced_exact q11EdgeS002G026082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P06AtanMagnitude = N3.frac (6993455955011769997929) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (1 : Int) * 937373016550000000000 < (6993455955011769997929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6056082938461769997928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082P06AtanShifted.lo = N3.frac (239824930079325488957180499479361455842539846158932183033466011472524657488498592505672663397390318873764906364293834230461311860920792067300235379903105606777590486502047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4cadec4af0aa61c2
  have hBridge24 : q11EdgeS002G026082P06AtanShifted.hi = N3.frac (239824930081086240149171348302239781227447674820907927733637938726926556765854242048095793600471085376976829788408117411358628202922239348456649410733819960119867916318049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04f481c0cd63d05f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (239824930081086240149171348302239781227447674820907927733637938726926556765854242048095793600471085376976829788408117411358628202922239348456649410733819960119867916318049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2587491107328642388997919548653985616346945979223516700914772989821976904438332971405103174624612819833799149947657934152390055324877088704168322754624449588645381074422431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P06AtanShifted.hi) = N3.frac (2587491107328642388997919548653985616346945979223516700914772989821976904438332971405103174624612819833799149947657934152390055324877088704168322754624449588645381074422431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (239824930079325488957180499479361455842539846158932183033466011472524657488498592505672663397390318873764906364293834230461311860920792067300235379903105606777590486502047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2587491107330403140198910023937598909415859186907318568894461435689904795747077467363291096506102312247943501430171897067104613530069816710337565845581470553931456326825313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P06AtanShifted.lo) = N3.frac (2587491107330403140198910023937598909415859186907318568894461435689904795747077467363291096506102312247943501430171897067104613530069816710337565845581470553931456326825313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082P06AtanPositive.lo = N3.frac (2587491107328642388997919548653985616346945979223516700914772989821976904438332971405103174624612819833799149947657934152390055324877088704168322754624449588645381074422431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90c16a1a3f92e54f
  have hBridge46 : q11EdgeS002G026082P06AtanPositive.hi = N3.frac (2587491107330403140198910023937598909415859186907318568894461435689904795747077467363291096506102312247943501430171897067104613530069816710337565845581470553931456326825313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddcf4335870b7966
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2587491107328642388997919548653985616346945979223516700914772989821976904438332971405103174624612819833799149947657934152390055324877088704168322754624449588645381074422431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2587491107328642388997919548653985616346945979223516700914772989821976904438332971405103174624612819833799149947657934152390055324877088704168322754624449588645381074422431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P06AtanShifted.hi) = q11EdgeS002G026082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2587491107330403140198910023937598909415859186907318568894461435689904795747077467363291096506102312247943501430171897067104613530069816710337565845581470553931456326825313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2587491107330403140198910023937598909415859186907318568894461435689904795747077467363291096506102312247943501430171897067104613530069816710337565845581470553931456326825313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P06AtanShifted.lo) = q11EdgeS002G026082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082P06AtanValue_exact : atanI q11EdgeS002G026082P06AtanArgument = q11EdgeS002G026082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082P06AtanArgument q11EdgeS002G026082P06AtanMagnitude q11EdgeS002G026082P06AtanPositive q11EdgeS002G026082P06AtanValue
    q11EdgeS002G026082P06AtanMagnitude_exact q11EdgeS002G026082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P06AtanArgument = N3.frac (6993455955011769997929) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (0 : Int) * 937373016550000000000 ≤ (6993455955011769997929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6993455955011769997929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P06AtanPositive.lo = N3.frac (2587491107328642388997919548653985616346945979223516700914772989821976904438332971405103174624612819833799149947657934152390055324877088704168322754624449588645381074422431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_90c16a1a3f92e54f
  have hBridge10 : q11EdgeS002G026082P06AtanPositive.hi = N3.frac (2587491107330403140198910023937598909415859186907318568894461435689904795747077467363291096506102312247943501430171897067104613530069816710337565845581470553931456326825313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddcf4335870b7966
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1580608135063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2587491107328642388997919548653985616346945979223516700914772989821976904438332971405103174624612819833799149947657934152390055324877088704168322754624449588645381074422431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1655422649833030468224576921374417576858182079818700084496247124005503292549662085226852020148538050558157897730557075959786482125591522519161780424848551962030907857043456 rfl
  have hInt13 : (2587491107328642388997919548653985616346945979223516700914772989821976904438332971405103174624612819833799149947657934152390055324877088704168322754624449588645381074422431 : Int) * 1099511627776 < ((1580608135063 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 144502642313963068576498882990807079045121642886498321781522159147455043132083096959633591531397896205290474907699069042779329899669799869597784092527448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS002G026082P06AtanPositive.lo) = N3.frac (1580608135063) 1099511627776 := root129_rdn_cert (1580608135063 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1580608135065 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2587491107330403140198910023937598909415859186907318568894461435689904795747077467363291096506102312247943501430171897067104613530069816710337565845581470553931456326825313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1791463776795621353981048238121692444637420927730197299803534725921408690735771726259606776184461928569515690098602285553374055961497641214397963104923942237953751030693887 rfl
  have hInt17 : (2587491107330403140198910023937598909415859186907318568894461435689904795747077467363291096506102312247943501430171897067104613530069816710337565845581470553931456326825313 : Int) * 1099511627776 ≤ (1580608135065 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8461515351372182820027566243532211265882794975001106474234557231549644945973455926878835495474018193932682539653859449191756063763681174361601412452057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS002G026082P06AtanPositive.hi) = N3.frac (1580608135065) 1099511627776 := root129_rup_cert (1580608135065 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082P06AtanValue.lo = N3.frac (1580608135063) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G026082P06AtanValue.hi = N3.frac (1580608135065) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1580608135063 : Int) * 1099511627776 = (1580608135063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082P06AtanPositive.lo) = q11EdgeS002G026082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1580608135065 : Int) * 1099511627776 = (1580608135065 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082P06AtanPositive.hi) = q11EdgeS002G026082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082P06 : EV := ⟨⟨((-179328023101 : Rat) / 274877906944), ((-717312092401 : Rat) / 1099511627776)⟩, ⟨((371371268523 : Rat) / 1099511627776), ((92842817131 : Rat) / 274877906944)⟩, ⟨((1580608135063 : Rat) / 1099511627776), ((1580608135065 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G026082P06AtU_exact : edge q11EdgeS002G026082P06U q11EdgeS002G026082Y = q11EdgeS002G026082P06 := by
  refine q11Edge082_exact q11EdgeS002G026082P06U q11EdgeS002G026082Y q11EdgeS002G026082P06LogArgument q11EdgeS002G026082P06AtanArgument q11EdgeS002G026082P06LogValue q11EdgeS002G026082P06AtanValue q11EdgeS002G026082P06
    q11EdgeS002G026082P06LogArgument_exact q11EdgeS002G026082P06AtanArgument_exact q11EdgeS002G026082P06LogValue_exact q11EdgeS002G026082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P06U = N3.frac (6993455955011769997929) (5033510732905781605000) := rfl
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
  have hInt18 : (0 : Int) * 5033510732905781605000 ≤ (6993455955011769997929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6993455955011769997929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082P06LogValue.lo = N3.frac (371371268523) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G026082P06LogValue.hi = N3.frac (92842817131) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (371371268523 : Int) * (1099511627776 : Int) = (371371268523 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.lo) = N3.frac (371371268523) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (92842817131 : Int) * (274877906944 : Int) = (92842817131 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.hi) = N3.frac (92842817131) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082P06AtanValue.lo = N3.frac (1580608135063) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G026082P06AtanValue.hi = N3.frac (1580608135065) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((371371268523 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-728140359253 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.lo) - (1 : Rat)) = N3.frac (-728140359253) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6993455955011769997929 : Int) * (-728140359253 : Int) * (5534403579365202698955107860480000 : Int) = (-5092217531502302412135429125987037 : Int) * 5033510732905781605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.lo) - (1 : Rat))) = N3.frac (-5092217531502302412135429125987037) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (1580608135063 : Int) * (8647505592758129217117356032 : Int) = (2315030336792928334832265625 : Int) * 1006702146581156321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082P06AtanValue.lo) = N3.frac (2315030336792928334832265625) (8647505592758129217117356032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5092217531502302412135429125987037 : Int) * 8647505592758129217117356032 + (2315030336792928334832265625 : Int) * 5534403579365202698955107860480000) * (5534403579365202698955107860480000 : Int) = (-3610598115954828277842779125987037 : Int) * 5534403579365202698955107860480000 * 8647505592758129217117356032 := rfl
  have hBridge57 : ((q11EdgeS002G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P06AtanValue.lo)) = N3.frac (-3610598115954828277842779125987037) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((92842817131 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-182035089813 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.hi) - (1 : Rat)) = N3.frac (-182035089813) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1383600894841300674738776965120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6993455955011769997929 : Int) * (-182035089813 : Int) * (1383600894841300674738776965120000 : Int) = (-1273054382873827239045104338997277 : Int) * 5033510732905781605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.hi) - (1 : Rat))) = N3.frac (-1273054382873827239045104338997277) (1383600894841300674738776965120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (1580608135065 : Int) * (8647505592758129217117356032 : Int) = (2315030336795857625508984375 : Int) * 1006702146581156321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082P06AtanValue.hi) = N3.frac (2315030336795857625508984375) (8647505592758129217117356032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1383600894841300674738776965120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8647505592758129217117356032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1383600894841300674738776965120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1273054382873827239045104338997277 : Int) * 8647505592758129217117356032 + (2315030336795857625508984375 : Int) * 1383600894841300674738776965120000) * (1383600894841300674738776965120000 : Int) = (-902649528986490018963666838997277 : Int) * 1383600894841300674738776965120000 * 8647505592758129217117356032 := rfl
  have hBridge77 : ((q11EdgeS002G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P06AtanValue.hi)) = N3.frac (-902649528986490018963666838997277) (1383600894841300674738776965120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5534403579365202698955107860480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-717312092404 : Int) * 5534403579365202698955107860480000 ≤ (-3610598115954828277842779125987037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4188589797607653242774865248780288 rfl
  have hInt80 : (-3610598115954828277842779125987037 : Int) * 1099511627776 < ((-717312092404 : Int)+1) * 5534403579365202698955107860480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1345813781757549456180242611699711 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P06AtanValue.lo))) = N3.frac (-717312092404) 1099511627776 := root129_rdn_cert (-717312092404 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1383600894841300674738776965120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-717312092401 : Int)-1) * 1383600894841300674738776965120000 < (-902649528986490018963666838997277 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 717618460568094868978021116674047 rfl
  have hInt84 : (-902649528986490018963666838997277 : Int) * 1099511627776 ≤ (-717312092401 : Int) * 1383600894841300674738776965120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 665982434273205805760755848445952 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P06AtanValue.hi))) = N3.frac (-717312092401) 1099511627776 := root129_rup_cert (-717312092401 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082P06.g.lo = N3.frac (-179328023101) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-717312092404 : Int) * 274877906944 = (-179328023101 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P06AtanValue.lo))) = q11EdgeS002G026082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082P06.g.hi = N3.frac (-717312092401) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-717312092401 : Int) * 1099511627776 = (-717312092401 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P06AtanValue.hi))) = q11EdgeS002G026082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082P06.l.lo = N3.frac (371371268523) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (371371268523 : Int) * 1099511627776 = (371371268523 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.lo) = q11EdgeS002G026082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082P06.l.hi = N3.frac (92842817131) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (92842817131 : Int) * 274877906944 = (92842817131 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P06LogValue.hi) = q11EdgeS002G026082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082P06.a.lo = N3.frac (1580608135063) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1580608135063 : Int) * 1099511627776 = (1580608135063 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G026082P06AtanValue.lo = q11EdgeS002G026082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082P06.a.hi = N3.frac (1580608135065) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1580608135065 : Int) * 1099511627776 = (1580608135065 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G026082P06AtanValue.hi = q11EdgeS002G026082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082P06_exact : edge (q11EdgeS002G026082X - pinnedEdge 6) q11EdgeS002G026082Y = q11EdgeS002G026082P06 := by
  rw [q11EdgeS002G026082P06U_exact]
  exact q11EdgeS002G026082P06AtU_exact

end Li2Lean.P0.Q11Data
end
