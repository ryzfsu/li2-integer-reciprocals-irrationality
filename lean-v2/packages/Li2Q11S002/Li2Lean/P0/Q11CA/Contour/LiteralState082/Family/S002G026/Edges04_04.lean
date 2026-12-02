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
def q11EdgeS002G026082P04U : Rat := ((8251833638238215399179 : Rat) / 5033510732905781605000)
def q11EdgeS002G026082P04LogArgument : Rat := ((68971426565315789306028986142810010313874041 : Rat) / 25336230298277698684051810035956376025000000)
def q11EdgeS002G026082P04AtanArgument : Rat := ((8251833638238215399179 : Rat) / 937373016550000000000)
theorem q11EdgeS002G026082P04U_exact : q11EdgeS002G026082X - pinnedEdge 4 = q11EdgeS002G026082P04U := by
  have hBridge1 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026966687917551602929 : Int) * 32 - (24 : Int) * 5033510732905781605000) * (5033510732905781605000 : Int) = (8251833638238215399179 : Int) * 5033510732905781605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G026082X - pinnedEdge 4) = N3.frac (8251833638238215399179) (5033510732905781605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082P04U = N3.frac (8251833638238215399179) (5033510732905781605000) := rfl
  have hInt9 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8251833638238215399179 : Int) * 5033510732905781605000 = (8251833638238215399179 : Int) * 5033510732905781605000 := rfl
  have hBridge12 : (q11EdgeS002G026082X - pinnedEdge 4) = q11EdgeS002G026082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G026082P04LogArgument_exact : q11EdgeS002G026082P04U ^ 2 + q11EdgeS002G026082Y ^ 2 = q11EdgeS002G026082P04LogArgument := by
  have hBridge1 : q11EdgeS002G026082P04U = N3.frac (8251833638238215399179) (5033510732905781605000) := rfl
  have hInt2 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8251833638238215399179 : Int) * (8251833638238215399179 : Int) * (25336230298277698684051810035956376025000000 : Int) = (68092758393159742732126486142810010313874041 : Int) * 5033510732905781605000 * 5033510732905781605000 := rfl
  have hBridge6 : (q11EdgeS002G026082P04U * q11EdgeS002G026082P04U) = N3.frac (68092758393159742732126486142810010313874041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04U ^ 2) = (q11EdgeS002G026082P04U * q11EdgeS002G026082P04U) := pow_two q11EdgeS002G026082P04U
  have hBridge8 : (q11EdgeS002G026082P04U ^ 2) = N3.frac (68092758393159742732126486142810010313874041) (25336230298277698684051810035956376025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68092758393159742732126486142810010313874041 : Int) * 1013449211931107947362072401438255041 + (35146726886241862956100000000000000 : Int) * 25336230298277698684051810035956376025000000) * (25336230298277698684051810035956376025000000 : Int) = (68971426565315789306028986142810010313874041 : Int) * 25336230298277698684051810035956376025000000 * 1013449211931107947362072401438255041 := rfl
  have hBridge21 : ((q11EdgeS002G026082P04U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = N3.frac (68971426565315789306028986142810010313874041) (25336230298277698684051810035956376025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G026082P04LogArgument = N3.frac (68971426565315789306028986142810010313874041) (25336230298277698684051810035956376025000000) := rfl
  have hInt23 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68971426565315789306028986142810010313874041 : Int) * 25336230298277698684051810035956376025000000 = (68971426565315789306028986142810010313874041 : Int) * 25336230298277698684051810035956376025000000 := rfl
  have hBridge26 : ((q11EdgeS002G026082P04U ^ 2) + (q11EdgeS002G026082Y ^ 2)) = q11EdgeS002G026082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G026082P04AtanArgument_exact : q11EdgeS002G026082P04U / q11EdgeS002G026082Y = q11EdgeS002G026082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G026082P04U = N3.frac (8251833638238215399179) (5033510732905781605000) := rfl
  have hBridge2 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := rfl
  have hInt3 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (187474603310000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8251833638238215399179 : Int) * 1006702146581156321 * (937373016550000000000 : Int) = (8251833638238215399179 : Int) * 5033510732905781605000 * (187474603310000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G026082P04U / q11EdgeS002G026082Y) = N3.frac (8251833638238215399179) (937373016550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G026082P04AtanArgument = N3.frac (8251833638238215399179) (937373016550000000000) := rfl
  have hInt10 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8251833638238215399179 : Int) * 937373016550000000000 = (8251833638238215399179 : Int) * 937373016550000000000 := rfl
  have hBridge13 : (q11EdgeS002G026082P04U / q11EdgeS002G026082Y) = q11EdgeS002G026082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G026082P04LogK : Int := 2
def q11EdgeS002G026082P04LogDown : Rat := ((748285011227 : Rat) / 1099511627776)
def q11EdgeS002G026082P04LogUp : Rat := ((187071252807 : Rat) / 274877906944)
def q11EdgeS002G026082P04LogY : Rat := ((-351226616549 : Rat) / 1847796639003)
theorem q11EdgeS002G026082P04LogK_exact : logRed q11EdgeS002G026082P04LogArgument = q11EdgeS002G026082P04LogK := by
  have hBridge1 : q11EdgeS002G026082P04LogArgument = N3.frac (68971426565315789306028986142810010313874041) (25336230298277698684051810035956376025000000) := rfl
  have hInt2 : (25336230298277698684051810035956376025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3817820122928991239422396930651277856943561 : Int) * 68971426565315789306028986142810010313874041 + (-10393041788307464520292898636777661335045176 : Int) * 25336230298277698684051810035956376025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G026082P04LogArgument.num = (68971426565315789306028986142810010313874041 : Int) ∧ q11EdgeS002G026082P04LogArgument.den = (25336230298277698684051810035956376025000000 : Nat) := N3.canonical hInt2 (3817820122928991239422396930651277856943561) (-10393041788307464520292898636777661335045176) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68971426565315789306028986142810010313874041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68971426565315789306028986142810010313874041 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68971426565315789306028986142810010313874041 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (68971426565315789306028986142810010313874041 : Int) * 1 * (50672460596555397368103620071912752050000000 : Int) = (68971426565315789306028986142810010313874041 : Int) * 25336230298277698684051810035956376025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G026082P04LogArgument / pow2z (1 : Int)) = N3.frac (68971426565315789306028986142810010313874041) (50672460596555397368103620071912752050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50672460596555397368103620071912752050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50672460596555397368103620071912752049999999 rfl
  have hInt41 : (4 : Int) * 50672460596555397368103620071912752050000000 < (68971426565315789306028986142810010313874041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4224437309725778445672478140779022741622122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G026082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G026082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G026082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68971426565315789306028986142810010313874041 : Int) - (Nat.log2 25336230298277698684051810035956376025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G026082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G026082P04LogDown_exact : rdn (q11EdgeS002G026082P04LogArgument / pow2z q11EdgeS002G026082P04LogK) = q11EdgeS002G026082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G026082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P04LogArgument = N3.frac (68971426565315789306028986142810010313874041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101344921193110794736207240143825504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68971426565315789306028986142810010313874041 : Int) * 1 * (101344921193110794736207240143825504100000000 : Int) = (68971426565315789306028986142810010313874041 : Int) * 25336230298277698684051810035956376025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P04LogArgument / pow2z q11EdgeS002G026082P04LogK) = N3.frac (68971426565315789306028986142810010313874041) (101344921193110794736207240143825504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101344921193110794736207240143825504100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (748285011227 : Int) * 101344921193110794736207240143825504100000000 ≤ (68971426565315789306028986142810010313874041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76871009108456770098829608717560965840962816 rfl
  have hInt18 : (68971426565315789306028986142810010313874041 : Int) * 1099511627776 < ((748285011227 : Int)+1) * 101344921193110794736207240143825504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24473912084654024637377631426264538259037183 rfl
  have hBridge19 : (rdn (q11EdgeS002G026082P04LogArgument / pow2z q11EdgeS002G026082P04LogK)) = N3.frac (748285011227) 1099511627776 := root129_rdn_cert (748285011227 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P04LogDown = N3.frac (748285011227) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748285011227 : Int) * 1099511627776 = (748285011227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G026082P04LogArgument / pow2z q11EdgeS002G026082P04LogK)) = q11EdgeS002G026082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P04LogUp_exact : rup (q11EdgeS002G026082P04LogArgument / pow2z q11EdgeS002G026082P04LogK) = q11EdgeS002G026082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G026082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G026082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G026082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P04LogArgument = N3.frac (68971426565315789306028986142810010313874041) (25336230298277698684051810035956376025000000) := rfl
  have hInt10 : (25336230298277698684051810035956376025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101344921193110794736207240143825504100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68971426565315789306028986142810010313874041 : Int) * 1 * (101344921193110794736207240143825504100000000 : Int) = (68971426565315789306028986142810010313874041 : Int) * 25336230298277698684051810035956376025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P04LogArgument / pow2z q11EdgeS002G026082P04LogK) = N3.frac (68971426565315789306028986142810010313874041) (101344921193110794736207240143825504100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101344921193110794736207240143825504100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((748285011228 : Int)-1) * 101344921193110794736207240143825504100000000 < (68971426565315789306028986142810010313874041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76871009108456770098829608717560965840962815 rfl
  have hInt18 : (68971426565315789306028986142810010313874041 : Int) * 1099511627776 ≤ (748285011228 : Int) * 101344921193110794736207240143825504100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24473912084654024637377631426264538259037184 rfl
  have hBridge19 : (rup (q11EdgeS002G026082P04LogArgument / pow2z q11EdgeS002G026082P04LogK)) = N3.frac (748285011228) 1099511627776 := root129_rup_cert (748285011228 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G026082P04LogUp = N3.frac (187071252807) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (748285011228 : Int) * 274877906944 = (187071252807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G026082P04LogArgument / pow2z q11EdgeS002G026082P04LogK)) = q11EdgeS002G026082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G026082P04LogY_exact : logCoordinate q11EdgeS002G026082P04LogDown = q11EdgeS002G026082P04LogY := by
  have hBridge1 : q11EdgeS002G026082P04LogDown = N3.frac (748285011227) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((748285011227 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-351226616549 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G026082P04LogDown - (1 : Rat)) = N3.frac (-351226616549) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((748285011227 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1847796639003 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G026082P04LogDown + (1 : Rat)) = N3.frac (1847796639003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-351226616549 : Int) * 1099511627776 * (1847796639003 : Int) = (-351226616549 : Int) * 1099511627776 * (1847796639003 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G026082P04LogDown - (1 : Rat)) / (q11EdgeS002G026082P04LogDown + (1 : Rat))) = N3.frac (-351226616549) (1847796639003) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G026082P04LogDown = ((q11EdgeS002G026082P04LogDown - (1 : Rat)) / (q11EdgeS002G026082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G026082P04LogDown = N3.frac (-351226616549) (1847796639003) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt23 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-351226616549 : Int) * 1847796639003 = (-351226616549 : Int) * 1847796639003 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G026082P04LogDown = q11EdgeS002G026082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G026082P04LogH0 : Rat := ((25835597024493732607757358677546026731180169965990839499036031184217111275526819985077058595569457040593228621774252131022324 : Rat) / 25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695)
def q11EdgeS002G026082P04LogH1 : Rat := ((2547026404904655023099688319672141536706373305371718219836136699389385691073381471789167490610212029 : Rat) / 7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855)
def q11EdgeS002G026082P04LogH2 : Rat := ((449468637926171257181470398207659537208032225634583441821696856030502858144 : Rat) / 2189211528293609321628392966010982613486973488101382016205788840763306450095)
def q11EdgeS002G026082P04LogH3 : Rat := ((18849415424113514235202012723276649052775332738625 : Rat) / 128235826860764223234107231875325342261505081132891)
def q11EdgeS002G026082P04LogH4 : Rat := ((4296457537307859848355412 : Rat) / 37557876610218614109174099)
def q11EdgeS002G026082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P04LogP1 : Rat := ((123360136172458280669401 : Rat) / 3414352419110783100834009)
def q11EdgeS002G026082P04LogP2 : Rat := ((15217723196487449945148815368517890628657698801 : Rat) / 11657802441887656657646111988665940205591371012081)
def q11EdgeS002G026082P04LogP3 : Rat := ((1877260405753468925695837188677611629609062945086066884692614515088201 : Rat) / 39803845968974714938698053927472411154308608874570582112832524377514662729)
def q11EdgeS002G026082P04LogP4 : Rat := ((231579099284912211090597718059857567832851117826735712993991136179459414010602041768836837601 : Rat) / 135904357774081810382341425653121790989837375113561158825394069384379531345438276907139706247950561)
def q11EdgeS002G026082P04LogP5 : Rat := ((28567629222482006409841313337254611353274915423281689032350263943744708413474175734224033934322049711408934206947001 : Rat) / 464025372733633590953914101693217206955202192886538647032513876026165635902208243845276106130948392419041070062466099429049)
def q11EdgeS002G026082P04LogP6 : Rat := ((3524106631009678786781079877251228267005312797330365100878650665010420376395046757357713408836623857838283074357229756982231810682809416401 : Rat) / 1584346153921864663590241871192659745337091029115155071642720849536181644689512140304284636623004777054384488078493614272917183960916567390621727441)
theorem q11EdgeS002G026082P04LogH6_exact : hsum (q11EdgeS002G026082P04LogY ^ 2) 6 0 = q11EdgeS002G026082P04LogH6 := by
  have hBridge1 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt2 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge6 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge8 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G026082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G026082P04LogH5_exact : hsum (q11EdgeS002G026082P04LogY ^ 2) 5 1 = q11EdgeS002G026082P04LogH5 := by
  have hBridge1 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt2 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge6 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge8 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123360136172458280669401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3414352419110783100834009 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH6)) = q11EdgeS002G026082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P04LogY ^ 2) 5 0 q11EdgeS002G026082P04LogH6 q11EdgeS002G026082P04LogH5 q11EdgeS002G026082P04LogH6_exact hBridge32
theorem q11EdgeS002G026082P04LogH4_exact : hsum (q11EdgeS002G026082P04LogY ^ 2) 4 2 = q11EdgeS002G026082P04LogH4 := by
  have hBridge1 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt2 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge6 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge8 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P04LogH4 = N3.frac (4296457537307859848355412) (37557876610218614109174099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37557876610218614109174099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123360136172458280669401 : Int) * (1 : Int) * (37557876610218614109174099 : Int) = (123360136172458280669401 : Int) * 3414352419110783100834009 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH5) = N3.frac (123360136172458280669401) (37557876610218614109174099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37557876610218614109174099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37557876610218614109174099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37557876610218614109174099 + (123360136172458280669401 : Int) * 9) * (37557876610218614109174099 : Int) = (4296457537307859848355412 : Int) * 9 * 37557876610218614109174099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH5)) = N3.frac (4296457537307859848355412) (37557876610218614109174099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37557876610218614109174099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37557876610218614109174099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4296457537307859848355412 : Int) * 37557876610218614109174099 = (4296457537307859848355412 : Int) * 37557876610218614109174099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH5)) = q11EdgeS002G026082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P04LogY ^ 2) 4 1 q11EdgeS002G026082P04LogH5 q11EdgeS002G026082P04LogH4 q11EdgeS002G026082P04LogH5_exact hBridge32
theorem q11EdgeS002G026082P04LogH3_exact : hsum (q11EdgeS002G026082P04LogY ^ 2) 3 3 = q11EdgeS002G026082P04LogH3 := by
  have hBridge1 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt2 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge6 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge8 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P04LogH3 = N3.frac (18849415424113514235202012723276649052775332738625) (128235826860764223234107231875325342261505081132891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P04LogH4 = N3.frac (4296457537307859848355412) (37557876610218614109174099) := rfl
  have hInt19 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37557876610218614109174099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128235826860764223234107231875325342261505081132891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123360136172458280669401 : Int) * (4296457537307859848355412 : Int) * (128235826860764223234107231875325342261505081132891 : Int) = (530011586861482344615265312515885872560321148212 : Int) * 3414352419110783100834009 * 37557876610218614109174099 := rfl
  have hBridge23 : ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH4) = N3.frac (530011586861482344615265312515885872560321148212) (128235826860764223234107231875325342261505081132891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128235826860764223234107231875325342261505081132891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128235826860764223234107231875325342261505081132891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128235826860764223234107231875325342261505081132891 + (530011586861482344615265312515885872560321148212 : Int) * 7) * (128235826860764223234107231875325342261505081132891 : Int) = (18849415424113514235202012723276649052775332738625 : Int) * 7 * 128235826860764223234107231875325342261505081132891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH4)) = N3.frac (18849415424113514235202012723276649052775332738625) (128235826860764223234107231875325342261505081132891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128235826860764223234107231875325342261505081132891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128235826860764223234107231875325342261505081132891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18849415424113514235202012723276649052775332738625 : Int) * 128235826860764223234107231875325342261505081132891 = (18849415424113514235202012723276649052775332738625 : Int) * 128235826860764223234107231875325342261505081132891 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH4)) = q11EdgeS002G026082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P04LogY ^ 2) 3 2 q11EdgeS002G026082P04LogH4 q11EdgeS002G026082P04LogH3 q11EdgeS002G026082P04LogH4_exact hBridge32
theorem q11EdgeS002G026082P04LogH2_exact : hsum (q11EdgeS002G026082P04LogY ^ 2) 2 4 = q11EdgeS002G026082P04LogH2 := by
  have hBridge1 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt2 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge6 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge8 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P04LogH2 = N3.frac (449468637926171257181470398207659537208032225634583441821696856030502858144) (2189211528293609321628392966010982613486973488101382016205788840763306450095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P04LogH3 = N3.frac (18849415424113514235202012723276649052775332738625) (128235826860764223234107231875325342261505081132891) := rfl
  have hInt19 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128235826860764223234107231875325342261505081132891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (437842305658721864325678593202196522697394697620276403241157768152661290019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123360136172458280669401 : Int) * (18849415424113514235202012723276649052775332738625 : Int) * (437842305658721864325678593202196522697394697620276403241157768152661290019 : Int) = (2325266453489878571158361001092602902127505602861407716107817575568313625 : Int) * 3414352419110783100834009 * 128235826860764223234107231875325342261505081132891 := rfl
  have hBridge23 : ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH3) = N3.frac (2325266453489878571158361001092602902127505602861407716107817575568313625) (437842305658721864325678593202196522697394697620276403241157768152661290019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (437842305658721864325678593202196522697394697620276403241157768152661290019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2189211528293609321628392966010982613486973488101382016205788840763306450095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 437842305658721864325678593202196522697394697620276403241157768152661290019 + (2325266453489878571158361001092602902127505602861407716107817575568313625 : Int) * 5) * (2189211528293609321628392966010982613486973488101382016205788840763306450095 : Int) = (449468637926171257181470398207659537208032225634583441821696856030502858144 : Int) * 5 * 437842305658721864325678593202196522697394697620276403241157768152661290019 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH3)) = N3.frac (449468637926171257181470398207659537208032225634583441821696856030502858144) (2189211528293609321628392966010982613486973488101382016205788840763306450095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2189211528293609321628392966010982613486973488101382016205788840763306450095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2189211528293609321628392966010982613486973488101382016205788840763306450095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (449468637926171257181470398207659537208032225634583441821696856030502858144 : Int) * 2189211528293609321628392966010982613486973488101382016205788840763306450095 = (449468637926171257181470398207659537208032225634583441821696856030502858144 : Int) * 2189211528293609321628392966010982613486973488101382016205788840763306450095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH3)) = q11EdgeS002G026082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P04LogY ^ 2) 2 3 q11EdgeS002G026082P04LogH3 q11EdgeS002G026082P04LogH2 q11EdgeS002G026082P04LogH3_exact hBridge32
theorem q11EdgeS002G026082P04LogH1_exact : hsum (q11EdgeS002G026082P04LogY ^ 2) 1 5 = q11EdgeS002G026082P04LogH1 := by
  have hBridge1 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt2 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge6 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge8 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P04LogH1 = N3.frac (2547026404904655023099688319672141536706373305371718219836136699389385691073381471789167490610212029) (7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P04LogH2 = N3.frac (449468637926171257181470398207659537208032225634583441821696856030502858144) (2189211528293609321628392966010982613486973488101382016205788840763306450095) := rfl
  have hInt19 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2189211528293609321628392966010982613486973488101382016205788840763306450095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123360136172458280669401 : Int) * (449468637926171257181470398207659537208032225634583441821696856030502858144 : Int) * (7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855 : Int) = (55446512379821832756762182698242035226021428289763641370578760675760949740346395158272876064451744 : Int) * 3414352419110783100834009 * 2189211528293609321628392966010982613486973488101382016205788840763306450095 := rfl
  have hBridge23 : ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH2) = N3.frac (55446512379821832756762182698242035226021428289763641370578760675760949740346395158272876064451744) (7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855 + (55446512379821832756762182698242035226021428289763641370578760675760949740346395158272876064451744 : Int) * 3) * (7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855 : Int) = (2547026404904655023099688319672141536706373305371718219836136699389385691073381471789167490610212029 : Int) * 3 * 7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH2)) = N3.frac (2547026404904655023099688319672141536706373305371718219836136699389385691073381471789167490610212029) (7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2547026404904655023099688319672141536706373305371718219836136699389385691073381471789167490610212029 : Int) * 7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855 = (2547026404904655023099688319672141536706373305371718219836136699389385691073381471789167490610212029 : Int) * 7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH2)) = q11EdgeS002G026082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P04LogY ^ 2) 1 4 q11EdgeS002G026082P04LogH2 q11EdgeS002G026082P04LogH1 q11EdgeS002G026082P04LogH2_exact hBridge32
theorem q11EdgeS002G026082P04LogH0_exact : hsum (q11EdgeS002G026082P04LogY ^ 2) 0 6 = q11EdgeS002G026082P04LogH0 := by
  have hBridge1 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt2 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge6 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge8 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G026082P04LogH0 = N3.frac (25835597024493732607757358677546026731180169965990839499036031184217111275526819985077058595569457040593228621774252131022324) (25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G026082P04LogH1 = N3.frac (2547026404904655023099688319672141536706373305371718219836136699389385691073381471789167490610212029) (7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855) := rfl
  have hInt19 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (123360136172458280669401 : Int) * (2547026404904655023099688319672141536706373305371718219836136699389385691073381471789167490610212029 : Int) * (25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695 : Int) = (314201524143885105292083084419080348644049357231213912247768002778001300905366573586872758367295457545969768338616662424629 : Int) * 3414352419110783100834009 * 7474739677574499571028778410921698504441055631245863735396673816140874223999105229892683843637280855 := rfl
  have hBridge23 : ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH1) = N3.frac (314201524143885105292083084419080348644049357231213912247768002778001300905366573586872758367295457545969768338616662424629) (25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695 + (314201524143885105292083084419080348644049357231213912247768002778001300905366573586872758367295457545969768338616662424629 : Int) * 1) * (25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695 : Int) = (25835597024493732607757358677546026731180169965990839499036031184217111275526819985077058595569457040593228621774252131022324 : Int) * 1 * 25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH1)) = N3.frac (25835597024493732607757358677546026731180169965990839499036031184217111275526819985077058595569457040593228621774252131022324) (25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25835597024493732607757358677546026731180169965990839499036031184217111275526819985077058595569457040593228621774252131022324 : Int) * 25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695 = (25835597024493732607757358677546026731180169965990839499036031184217111275526819985077058595569457040593228621774252131022324 : Int) * 25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G026082P04LogY ^ 2) * q11EdgeS002G026082P04LogH1)) = q11EdgeS002G026082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G026082P04LogY ^ 2) 0 5 q11EdgeS002G026082P04LogH1 q11EdgeS002G026082P04LogH0 q11EdgeS002G026082P04LogH1_exact hBridge32
theorem q11EdgeS002G026082P04LogP0_exact : (q11EdgeS002G026082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P04LogP0 := by
  have hBridge1 : q11EdgeS002G026082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G026082P04LogP1_exact : (q11EdgeS002G026082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P04LogP1 := by
  have hBridge1 : q11EdgeS002G026082P04LogP1 = N3.frac (123360136172458280669401) (3414352419110783100834009) := rfl
  have hBridge2 : q11EdgeS002G026082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt4 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge8 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge10 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (123360136172458280669401 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1 * 3414352419110783100834009 := rfl
  have hBridge15 : (q11EdgeS002G026082P04LogP0 * (q11EdgeS002G026082P04LogY ^ 2)) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123360136172458280669401 : Int) * 3414352419110783100834009 = (123360136172458280669401 : Int) * 3414352419110783100834009 := rfl
  have hBridge19 : (q11EdgeS002G026082P04LogP0 * (q11EdgeS002G026082P04LogY ^ 2)) = q11EdgeS002G026082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P04LogY ^ 2) 0 q11EdgeS002G026082P04LogP0 q11EdgeS002G026082P04LogP1 q11EdgeS002G026082P04LogP0_exact hBridge19
theorem q11EdgeS002G026082P04LogP2_exact : (q11EdgeS002G026082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P04LogP2 := by
  have hBridge1 : q11EdgeS002G026082P04LogP2 = N3.frac (15217723196487449945148815368517890628657698801) (11657802441887656657646111988665940205591371012081) := rfl
  have hBridge2 : q11EdgeS002G026082P04LogP1 = N3.frac (123360136172458280669401) (3414352419110783100834009) := rfl
  have hBridge3 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt4 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge8 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge10 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge9.trans hBridge8
  have hInt11 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11657802441887656657646111988665940205591371012081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123360136172458280669401 : Int) * (123360136172458280669401 : Int) * (11657802441887656657646111988665940205591371012081 : Int) = (15217723196487449945148815368517890628657698801 : Int) * 3414352419110783100834009 * 3414352419110783100834009 := rfl
  have hBridge15 : (q11EdgeS002G026082P04LogP1 * (q11EdgeS002G026082P04LogY ^ 2)) = N3.frac (15217723196487449945148815368517890628657698801) (11657802441887656657646111988665940205591371012081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11657802441887656657646111988665940205591371012081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11657802441887656657646111988665940205591371012081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15217723196487449945148815368517890628657698801 : Int) * 11657802441887656657646111988665940205591371012081 = (15217723196487449945148815368517890628657698801 : Int) * 11657802441887656657646111988665940205591371012081 := rfl
  have hBridge19 : (q11EdgeS002G026082P04LogP1 * (q11EdgeS002G026082P04LogY ^ 2)) = q11EdgeS002G026082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P04LogY ^ 2) 1 q11EdgeS002G026082P04LogP1 q11EdgeS002G026082P04LogP2 q11EdgeS002G026082P04LogP1_exact hBridge19
theorem q11EdgeS002G026082P04LogP3_exact : (q11EdgeS002G026082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P04LogP3 := by
  have hBridge1 : q11EdgeS002G026082P04LogP3 = N3.frac (1877260405753468925695837188677611629609062945086066884692614515088201) (39803845968974714938698053927472411154308608874570582112832524377514662729) := rfl
  have hBridge2 : q11EdgeS002G026082P04LogP2 = N3.frac (15217723196487449945148815368517890628657698801) (11657802441887656657646111988665940205591371012081) := rfl
  have hBridge3 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt4 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge8 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge10 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge9.trans hBridge8
  have hInt11 : (11657802441887656657646111988665940205591371012081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39803845968974714938698053927472411154308608874570582112832524377514662729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15217723196487449945148815368517890628657698801 : Int) * (123360136172458280669401 : Int) * (39803845968974714938698053927472411154308608874570582112832524377514662729 : Int) = (1877260405753468925695837188677611629609062945086066884692614515088201 : Int) * 11657802441887656657646111988665940205591371012081 * 3414352419110783100834009 := rfl
  have hBridge15 : (q11EdgeS002G026082P04LogP2 * (q11EdgeS002G026082P04LogY ^ 2)) = N3.frac (1877260405753468925695837188677611629609062945086066884692614515088201) (39803845968974714938698053927472411154308608874570582112832524377514662729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39803845968974714938698053927472411154308608874570582112832524377514662729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39803845968974714938698053927472411154308608874570582112832524377514662729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1877260405753468925695837188677611629609062945086066884692614515088201 : Int) * 39803845968974714938698053927472411154308608874570582112832524377514662729 = (1877260405753468925695837188677611629609062945086066884692614515088201 : Int) * 39803845968974714938698053927472411154308608874570582112832524377514662729 := rfl
  have hBridge19 : (q11EdgeS002G026082P04LogP2 * (q11EdgeS002G026082P04LogY ^ 2)) = q11EdgeS002G026082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P04LogY ^ 2) 2 q11EdgeS002G026082P04LogP2 q11EdgeS002G026082P04LogP3 q11EdgeS002G026082P04LogP2_exact hBridge19
theorem q11EdgeS002G026082P04LogP4_exact : (q11EdgeS002G026082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P04LogP4 := by
  have hBridge1 : q11EdgeS002G026082P04LogP4 = N3.frac (231579099284912211090597718059857567832851117826735712993991136179459414010602041768836837601) (135904357774081810382341425653121790989837375113561158825394069384379531345438276907139706247950561) := rfl
  have hBridge2 : q11EdgeS002G026082P04LogP3 = N3.frac (1877260405753468925695837188677611629609062945086066884692614515088201) (39803845968974714938698053927472411154308608874570582112832524377514662729) := rfl
  have hBridge3 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt4 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge8 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge10 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge9.trans hBridge8
  have hInt11 : (39803845968974714938698053927472411154308608874570582112832524377514662729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (135904357774081810382341425653121790989837375113561158825394069384379531345438276907139706247950561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1877260405753468925695837188677611629609062945086066884692614515088201 : Int) * (123360136172458280669401 : Int) * (135904357774081810382341425653121790989837375113561158825394069384379531345438276907139706247950561 : Int) = (231579099284912211090597718059857567832851117826735712993991136179459414010602041768836837601 : Int) * 39803845968974714938698053927472411154308608874570582112832524377514662729 * 3414352419110783100834009 := rfl
  have hBridge15 : (q11EdgeS002G026082P04LogP3 * (q11EdgeS002G026082P04LogY ^ 2)) = N3.frac (231579099284912211090597718059857567832851117826735712993991136179459414010602041768836837601) (135904357774081810382341425653121790989837375113561158825394069384379531345438276907139706247950561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (135904357774081810382341425653121790989837375113561158825394069384379531345438276907139706247950561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (135904357774081810382341425653121790989837375113561158825394069384379531345438276907139706247950561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231579099284912211090597718059857567832851117826735712993991136179459414010602041768836837601 : Int) * 135904357774081810382341425653121790989837375113561158825394069384379531345438276907139706247950561 = (231579099284912211090597718059857567832851117826735712993991136179459414010602041768836837601 : Int) * 135904357774081810382341425653121790989837375113561158825394069384379531345438276907139706247950561 := rfl
  have hBridge19 : (q11EdgeS002G026082P04LogP3 * (q11EdgeS002G026082P04LogY ^ 2)) = q11EdgeS002G026082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P04LogY ^ 2) 3 q11EdgeS002G026082P04LogP3 q11EdgeS002G026082P04LogP4 q11EdgeS002G026082P04LogP3_exact hBridge19
theorem q11EdgeS002G026082P04LogP5_exact : (q11EdgeS002G026082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P04LogP5 := by
  have hBridge1 : q11EdgeS002G026082P04LogP5 = N3.frac (28567629222482006409841313337254611353274915423281689032350263943744708413474175734224033934322049711408934206947001) (464025372733633590953914101693217206955202192886538647032513876026165635902208243845276106130948392419041070062466099429049) := rfl
  have hBridge2 : q11EdgeS002G026082P04LogP4 = N3.frac (231579099284912211090597718059857567832851117826735712993991136179459414010602041768836837601) (135904357774081810382341425653121790989837375113561158825394069384379531345438276907139706247950561) := rfl
  have hBridge3 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt4 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge8 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge10 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge9.trans hBridge8
  have hInt11 : (135904357774081810382341425653121790989837375113561158825394069384379531345438276907139706247950561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (464025372733633590953914101693217206955202192886538647032513876026165635902208243845276106130948392419041070062466099429049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231579099284912211090597718059857567832851117826735712993991136179459414010602041768836837601 : Int) * (123360136172458280669401 : Int) * (464025372733633590953914101693217206955202192886538647032513876026165635902208243845276106130948392419041070062466099429049 : Int) = (28567629222482006409841313337254611353274915423281689032350263943744708413474175734224033934322049711408934206947001 : Int) * 135904357774081810382341425653121790989837375113561158825394069384379531345438276907139706247950561 * 3414352419110783100834009 := rfl
  have hBridge15 : (q11EdgeS002G026082P04LogP4 * (q11EdgeS002G026082P04LogY ^ 2)) = N3.frac (28567629222482006409841313337254611353274915423281689032350263943744708413474175734224033934322049711408934206947001) (464025372733633590953914101693217206955202192886538647032513876026165635902208243845276106130948392419041070062466099429049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (464025372733633590953914101693217206955202192886538647032513876026165635902208243845276106130948392419041070062466099429049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (464025372733633590953914101693217206955202192886538647032513876026165635902208243845276106130948392419041070062466099429049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28567629222482006409841313337254611353274915423281689032350263943744708413474175734224033934322049711408934206947001 : Int) * 464025372733633590953914101693217206955202192886538647032513876026165635902208243845276106130948392419041070062466099429049 = (28567629222482006409841313337254611353274915423281689032350263943744708413474175734224033934322049711408934206947001 : Int) * 464025372733633590953914101693217206955202192886538647032513876026165635902208243845276106130948392419041070062466099429049 := rfl
  have hBridge19 : (q11EdgeS002G026082P04LogP4 * (q11EdgeS002G026082P04LogY ^ 2)) = q11EdgeS002G026082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P04LogY ^ 2) 4 q11EdgeS002G026082P04LogP4 q11EdgeS002G026082P04LogP5 q11EdgeS002G026082P04LogP4_exact hBridge19
theorem q11EdgeS002G026082P04LogP6_exact : (q11EdgeS002G026082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P04LogP6 := by
  have hBridge1 : q11EdgeS002G026082P04LogP6 = N3.frac (3524106631009678786781079877251228267005312797330365100878650665010420376395046757357713408836623857838283074357229756982231810682809416401) (1584346153921864663590241871192659745337091029115155071642720849536181644689512140304284636623004777054384488078493614272917183960916567390621727441) := rfl
  have hBridge2 : q11EdgeS002G026082P04LogP5 = N3.frac (28567629222482006409841313337254611353274915423281689032350263943744708413474175734224033934322049711408934206947001) (464025372733633590953914101693217206955202192886538647032513876026165635902208243845276106130948392419041070062466099429049) := rfl
  have hBridge3 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hInt4 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge8 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge10 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge9.trans hBridge8
  have hInt11 : (464025372733633590953914101693217206955202192886538647032513876026165635902208243845276106130948392419041070062466099429049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1584346153921864663590241871192659745337091029115155071642720849536181644689512140304284636623004777054384488078493614272917183960916567390621727441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28567629222482006409841313337254611353274915423281689032350263943744708413474175734224033934322049711408934206947001 : Int) * (123360136172458280669401 : Int) * (1584346153921864663590241871192659745337091029115155071642720849536181644689512140304284636623004777054384488078493614272917183960916567390621727441 : Int) = (3524106631009678786781079877251228267005312797330365100878650665010420376395046757357713408836623857838283074357229756982231810682809416401 : Int) * 464025372733633590953914101693217206955202192886538647032513876026165635902208243845276106130948392419041070062466099429049 * 3414352419110783100834009 := rfl
  have hBridge15 : (q11EdgeS002G026082P04LogP5 * (q11EdgeS002G026082P04LogY ^ 2)) = N3.frac (3524106631009678786781079877251228267005312797330365100878650665010420376395046757357713408836623857838283074357229756982231810682809416401) (1584346153921864663590241871192659745337091029115155071642720849536181644689512140304284636623004777054384488078493614272917183960916567390621727441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1584346153921864663590241871192659745337091029115155071642720849536181644689512140304284636623004777054384488078493614272917183960916567390621727441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1584346153921864663590241871192659745337091029115155071642720849536181644689512140304284636623004777054384488078493614272917183960916567390621727441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3524106631009678786781079877251228267005312797330365100878650665010420376395046757357713408836623857838283074357229756982231810682809416401 : Int) * 1584346153921864663590241871192659745337091029115155071642720849536181644689512140304284636623004777054384488078493614272917183960916567390621727441 = (3524106631009678786781079877251228267005312797330365100878650665010420376395046757357713408836623857838283074357229756982231810682809416401 : Int) * 1584346153921864663590241871192659745337091029115155071642720849536181644689512140304284636623004777054384488078493614272917183960916567390621727441 := rfl
  have hBridge19 : (q11EdgeS002G026082P04LogP5 * (q11EdgeS002G026082P04LogY ^ 2)) = q11EdgeS002G026082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P04LogY ^ 2) 5 q11EdgeS002G026082P04LogP5 q11EdgeS002G026082P04LogP6 q11EdgeS002G026082P04LogP5_exact hBridge19
def q11EdgeS002G026082P04LogPositive : QI := ⟨((1101113518703 : Rat) / 1099511627776), ((550556760317 : Rat) / 549755813888)⟩
theorem q11EdgeS002G026082P04LogPositive_exact : logPos q11EdgeS002G026082P04LogArgument q11EdgeS002G026082P04LogK = q11EdgeS002G026082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G026082P04LogArgument q11EdgeS002G026082P04LogK q11EdgeS002G026082P04LogDown q11EdgeS002G026082P04LogUp q11EdgeS002G026082P04LogY q11EdgeS002G026082P04LogH0 q11EdgeS002G026082P04LogP6 q11EdgeS002G026082P04LogPositive
    q11EdgeS002G026082P04LogDown_exact q11EdgeS002G026082P04LogUp_exact q11EdgeS002G026082P04LogY_exact q11EdgeS002G026082P04LogH0_exact q11EdgeS002G026082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P04LogDown = N3.frac (748285011227) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082P04LogUp = N3.frac (187071252807) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G026082P04LogY = N3.frac (-351226616549) (1847796639003) := rfl
  have hBridge7 : q11EdgeS002G026082P04LogH0 = N3.frac (25835597024493732607757358677546026731180169965990839499036031184217111275526819985077058595569457040593228621774252131022324) (25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695) := rfl
  have hBridge8 : q11EdgeS002G026082P04LogP6 = N3.frac (3524106631009678786781079877251228267005312797330365100878650665010420376395046757357713408836623857838283074357229756982231810682809416401) (1584346153921864663590241871192659745337091029115155071642720849536181644689512140304284636623004777054384488078493614272917183960916567390621727441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (748285011227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748285011226 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G026082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1847796639003 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1847796639002 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-351226616549 : Int) * 1 < (0 : Int) * 1847796639003 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351226616548 rfl
  have hBridge16 : q11EdgeS002G026082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G026082P04LogY) = N3.frac (351226616549) (1847796639003) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-351226616549) (1847796639003))
  have hInt18 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-351226616549 : Int) * (25835597024493732607757358677546026731180169965990839499036031184217111275526819985077058595569457040593228621774252131022324 : Int) * (47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085 : Int) = (-9074149329436345583478531639071516067010721458877710955574531379873829722733922690864009961562878158292566236625797005263823898906839876 : Int) * 1847796639003 * 25521395500349847502465275593126946382536120608759625586788263181439109974621453411490185837202161583047258853435635468597695 := rfl
  have hBridge22 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogH0) = N3.frac (-9074149329436345583478531639071516067010721458877710955574531379873829722733922690864009961562878158292566236625797005263823898906839876) (47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9074149329436345583478531639071516067010721458877710955574531379873829722733922690864009961562878158292566236625797005263823898906839876 : Int) * (47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085 : Int) = (-18148298658872691166957063278143032134021442917755421911149062759747659445467845381728019923125756316585132473251594010527647797813679752 : Int) * 1 * 47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogH0)) = N3.frac (-18148298658872691166957063278143032134021442917755421911149062759747659445467845381728019923125756316585132473251594010527647797813679752) (47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1584346153921864663590241871192659745337091029115155071642720849536181644689512140304284636623004777054384488078493614272917183960916567390621727441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2927549498234151232456680196777638324518050704872045958432569259803109314499381276338022125272237391031904991616339222100694282091145092135690577788025735981323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351226616549 : Int) * (3524106631009678786781079877251228267005312797330365100878650665010420376395046757357713408836623857838283074357229756982231810682809416401 : Int) * (2927549498234151232456680196777638324518050704872045958432569259803109314499381276338022125272237391031904991616339222100694282091145092135690577788025735981323 : Int) = (1237760048367424683952417872055457138674744786413754694160477540100138768629399338389403451872896555904711737409783590501490787576921064760320498620149 : Int) * 1847796639003 * 1584346153921864663590241871192659745337091029115155071642720849536181644689512140304284636623004777054384488078493614272917183960916567390621727441 := rfl
  have hBridge32 : ((-q11EdgeS002G026082P04LogY) * q11EdgeS002G026082P04LogP6) = N3.frac (1237760048367424683952417872055457138674744786413754694160477540100138768629399338389403451872896555904711737409783590501490787576921064760320498620149) (2927549498234151232456680196777638324518050704872045958432569259803109314499381276338022125272237391031904991616339222100694282091145092135690577788025735981323) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1847796639003 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-351226616549 : Int) * (-351226616549 : Int) * (3414352419110783100834009 : Int) = (123360136172458280669401 : Int) * 1847796639003 * 1847796639003 := rfl
  have hBridge37 : (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) = N3.frac (123360136172458280669401) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G026082P04LogY ^ 2) = (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogY) := pow_two q11EdgeS002G026082P04LogY
  have hBridge39 : (q11EdgeS002G026082P04LogY ^ 2) = N3.frac (123360136172458280669401) (3414352419110783100834009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3414352419110783100834009 - (123360136172458280669401 : Int) * 1) * (3414352419110783100834009 : Int) = (3290992282938324820164608 : Int) * 1 * 3414352419110783100834009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G026082P04LogY ^ 2)) = N3.frac (3290992282938324820164608) (3414352419110783100834009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2927549498234151232456680196777638324518050704872045958432569259803109314499381276338022125272237391031904991616339222100694282091145092135690577788025735981323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3414352419110783100834009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2821777492177485569289804275984970281254026747422611620166294752328201837177665660542535003920276911599363107482078513924833503713384141938900403375657111781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3290992282938324820164608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1237760048367424683952417872055457138674744786413754694160477540100138768629399338389403451872896555904711737409783590501490787576921064760320498620149 : Int) * 3414352419110783100834009 * (2821777492177485569289804275984970281254026747422611620166294752328201837177665660542535003920276911599363107482078513924833503713384141938900403375657111781376 : Int) = (1237760048367424683952417872055457138674744786413754694160477540100138768629399338389403451872896555904711737409783590501490787576921064760320498620149 : Int) * 2927549498234151232456680196777638324518050704872045958432569259803109314499381276338022125272237391031904991616339222100694282091145092135690577788025735981323 * (3290992282938324820164608 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G026082P04LogY) * q11EdgeS002G026082P04LogP6) / ((1 : Rat) - (q11EdgeS002G026082P04LogY ^ 2))) = N3.frac (1237760048367424683952417872055457138674744786413754694160477540100138768629399338389403451872896555904711737409783590501490787576921064760320498620149) (2821777492177485569289804275984970281254026747422611620166294752328201837177665660542535003920276911599363107482078513924833503713384141938900403375657111781376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2821777492177485569289804275984970281254026747422611620166294752328201837177665660542535003920276911599363107482078513924833503713384141938900403375657111781376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1410888746088742784644902137992485140627013373711305810083147376164100918588832830271267501960138455799681553741039256962416751856692070969450201687828555890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1237760048367424683952417872055457138674744786413754694160477540100138768629399338389403451872896555904711737409783590501490787576921064760320498620149 : Int) * (1410888746088742784644902137992485140627013373711305810083147376164100918588832830271267501960138455799681553741039256962416751856692070969450201687828555890688 : Int) = (1237760048367424683952417872055457138674744786413754694160477540100138768629399338389403451872896555904711737409783590501490787576921064760320498620149 : Int) * 1 * 2821777492177485569289804275984970281254026747422611620166294752328201837177665660542535003920276911599363107482078513924833503713384141938900403375657111781376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G026082P04LogY) * q11EdgeS002G026082P04LogP6) / ((1 : Rat) - (q11EdgeS002G026082P04LogY ^ 2)))) = N3.frac (1237760048367424683952417872055457138674744786413754694160477540100138768629399338389403451872896555904711737409783590501490787576921064760320498620149) (1410888746088742784644902137992485140627013373711305810083147376164100918588832830271267501960138455799681553741039256962416751856692070969450201687828555890688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G026082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G026082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G026082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G026082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((187071252807 : Int) * 1099511627776 - (748285011227 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G026082P04LogUp - q11EdgeS002G026082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (748285011227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (748285011227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (748285011227 : Int) = (1 : Int) * 1099511627776 * (748285011227 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G026082P04LogUp - q11EdgeS002G026082P04LogDown) / q11EdgeS002G026082P04LogDown) = N3.frac (1) (748285011227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1410888746088742784644902137992485140627013373711305810083147376164100918588832830271267501960138455799681553741039256962416751856692070969450201687828555890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (77598881034880853155469617589586682734485735554121819554573105689025550522385805664919712607807615068982485455757159132932921352118063903319761092830570573987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18148298658872691166957063278143032134021442917755421911149062759747659445467845381728019923125756316585132473251594010527647797813679752 : Int) * 1410888746088742784644902137992485140627013373711305810083147376164100918588832830271267501960138455799681553741039256962416751856692070969450201687828555890688 - (1237760048367424683952417872055457138674744786413754694160477540100138768629399338389403451872896555904711737409783590501490787576921064760320498620149 : Int) * 47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085) * (77598881034880853155469617589586682734485735554121819554573105689025550522385805664919712607807615068982485455757159132932921352118063903319761092830570573987840 : Int) = (-29862955485481790923411149198155298133522741176278517657109202198062290855386847148508321586290411867615957875783175193160256428090767391552421841585406842416803 : Int) * 47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085 * 1410888746088742784644902137992485140627013373711305810083147376164100918588832830271267501960138455799681553741039256962416751856692070969450201687828555890688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P04LogY) * q11EdgeS002G026082P04LogP6) / ((1 : Rat) - (q11EdgeS002G026082P04LogY ^ 2))))) = N3.frac (-29862955485481790923411149198155298133522741176278517657109202198062290855386847148508321586290411867615957875783175193160256428090767391552421841585406842416803) (77598881034880853155469617589586682734485735554121819554573105689025550522385805664919712607807615068982485455757159132932921352118063903319761092830570573987840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G026082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (77598881034880853155469617589586682734485735554121819554573105689025550522385805664919712607807615068982485455757159132932921352118063903319761092830570573987840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7400405982482991519495927580794018052528928332721883731324492043402247478712635580532046566754113680742500825477329171460430274211698904354072675021225984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-29862955485481790923411149198155298133522741176278517657109202198062290855386847148508321586290411867615957875783175193160256428090767391552421841585406842416803 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 77598881034880853155469617589586682734485735554121819554573105689025550522385805664919712607807615068982485455757159132932921352118063903319761092830570573987840) * (7400405982482991519495927580794018052528928332721883731324492043402247478712635580532046566754113680742500825477329171460430274211698904354072675021225984000000000000000000000 : Int) = (7411187717665363119219136218775011685055901821580933499029575998946256761023307678773698590366246859059197867387338950939410416610731393258504756858041227065617189540763160781 : Int) * 77598881034880853155469617589586682734485735554121819554573105689025550522385805664919712607807615068982485455757159132932921352118063903319761092830570573987840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P04LogY) * q11EdgeS002G026082P04LogP6) / ((1 : Rat) - (q11EdgeS002G026082P04LogY ^ 2))))) + ((q11EdgeS002G026082P04LogK : Rat) * L2.lo)) = N3.frac (7411187717665363119219136218775011685055901821580933499029575998946256761023307678773698590366246859059197867387338950939410416610731393258504756858041227065617189540763160781) (7400405982482991519495927580794018052528928332721883731324492043402247478712635580532046566754113680742500825477329171460430274211698904354072675021225984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1410888746088742784644902137992485140627013373711305810083147376164100918588832830271267501960138455799681553741039256962416751856692070969450201687828555890688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25866293678293617718489872529862227578161911851373939851524368563008516840795268554973237535935871689660828485252386377644307117372687967773253697610190191329280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18148298658872691166957063278143032134021442917755421911149062759747659445467845381728019923125756316585132473251594010527647797813679752 : Int) * 1410888746088742784644902137992485140627013373711305810083147376164100918588832830271267501960138455799681553741039256962416751856692070969450201687828555890688 + (1237760048367424683952417872055457138674744786413754694160477540100138768629399338389403451872896555904711737409783590501490787576921064760320498620149 : Int) * 47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085) * (25866293678293617718489872529862227578161911851373939851524368563008516840795268554973237535935871689660828485252386377644307117372687967773253697610190191329280 : Int) = (-9954318449776061867664811321129777402474151974018863717198728613469920481457194199758131454485344053865778908754961359361353824308926919363701572650050664733471 : Int) * 47158348828212735725718929997696098852762832796112278479992034388070999383801214240970513731702025894201250772290502598264317770552898085 * 1410888746088742784644902137992485140627013373711305810083147376164100918588832830271267501960138455799681553741039256962416751856692070969450201687828555890688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P04LogY) * q11EdgeS002G026082P04LogP6) / ((1 : Rat) - (q11EdgeS002G026082P04LogY ^ 2))))) = N3.frac (-9954318449776061867664811321129777402474151974018863717198728613469920481457194199758131454485344053865778908754961359361353824308926919363701572650050664733471) (25866293678293617718489872529862227578161911851373939851524368563008516840795268554973237535935871689660828485252386377644307117372687967773253697610190191329280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25866293678293617718489872529862227578161911851373939851524368563008516840795268554973237535935871689660828485252386377644307117372687967773253697610190191329280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748285011227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25866293678293617718489872529862227578161911851373939851524368563008516840795268554973237535935871689660828485252386377644307117372687967773253697610190191329280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9954318449776061867664811321129777402474151974018863717198728613469920481457194199758131454485344053865778908754961359361353824308926919363701572650050664733471 : Int) * 748285011227 + (1 : Int) * 25866293678293617718489872529862227578161911851373939851524368563008516840795268554973237535935871689660828485252386377644307117372687967773253697610190191329280) * (25866293678293617718489872529862227578161911851373939851524368563008516840795268554973237535935871689660828485252386377644307117372687967773253697610190191329280 : Int) = (-9954318449741494432409253582962711182881069418299286204903711060912589643605499724685369877127680852623670472337674613230702952557085081080902412481415609260831 : Int) * 25866293678293617718489872529862227578161911851373939851524368563008516840795268554973237535935871689660828485252386377644307117372687967773253697610190191329280 * 748285011227 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P04LogY) * q11EdgeS002G026082P04LogP6) / ((1 : Rat) - (q11EdgeS002G026082P04LogY ^ 2))))) + ((q11EdgeS002G026082P04LogUp - q11EdgeS002G026082P04LogDown) / q11EdgeS002G026082P04LogDown)) = N3.frac (-9954318449741494432409253582962711182881069418299286204903711060912589643605499724685369877127680852623670472337674613230702952557085081080902412481415609260831) (25866293678293617718489872529862227578161911851373939851524368563008516840795268554973237535935871689660828485252386377644307117372687967773253697610190191329280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G026082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25866293678293617718489872529862227578161911851373939851524368563008516840795268554973237535935871689660828485252386377644307117372687967773253697610190191329280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2466801994160997173165309193598006017509642777573961243774830681134082492904211860177348855584704560247500275159109723820143424737232968118024225007075328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9954318449741494432409253582962711182881069418299286204903711060912589643605499724685369877127680852623670472337674613230702952557085081080902412481415609260831 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 25866293678293617718489872529862227578161911851373939851524368563008516840795268554973237535935871689660828485252386377644307117372687967773253697610190191329280) * (2466801994160997173165309193598006017509642777573961243774830681134082492904211860177348855584704560247500275159109723820143424737232968118024225007075328000000000000000000000 : Int) = (2470395910219957529936530940015131404173604496040990246284847492000054259559226128629314447621374689290471411193886752503984601065672851586338020519166645035950839474506818833 : Int) * 25866293678293617718489872529862227578161911851373939851524368563008516840795268554973237535935871689660828485252386377644307117372687967773253697610190191329280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P04LogY) * q11EdgeS002G026082P04LogP6) / ((1 : Rat) - (q11EdgeS002G026082P04LogY ^ 2))))) + ((q11EdgeS002G026082P04LogUp - q11EdgeS002G026082P04LogDown) / q11EdgeS002G026082P04LogDown)) + ((q11EdgeS002G026082P04LogK : Rat) * L2.hi)) = N3.frac (2470395910219957529936530940015131404173604496040990246284847492000054259559226128629314447621374689290471411193886752503984601065672851586338020519166645035950839474506818833) (2466801994160997173165309193598006017509642777573961243774830681134082492904211860177348855584704560247500275159109723820143424737232968118024225007075328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7400405982482991519495927580794018052528928332721883731324492043402247478712635580532046566754113680742500825477329171460430274211698904354072675021225984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1101113518703 : Int) * 7400405982482991519495927580794018052528928332721883731324492043402247478712635580532046566754113680742500825477329171460430274211698904354072675021225984000000000000000000000 ≤ (7411187717665363119219136218775011685055901821580933499029575998946256761023307678773698590366246859059197867387338950939410416610731393258504756858041227065617189540763160781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1163140784879770587023210075403501260991188354453926373724715151102204697552540657116023609580045494696800699057366949764643050680147387618050470659605282050824815612113453056 rfl
  have hInt115 : (7411187717665363119219136218775011685055901821580933499029575998946256761023307678773698590366246859059197867387338950939410416610731393258504756858041227065617189540763160781 : Int) * 1099511627776 < ((1101113518703 : Int)+1) * 7400405982482991519495927580794018052528928332721883731324492043402247478712635580532046566754113680742500825477329171460430274211698904354072675021225984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6237265197603220932472717505390516791537739978267957357599776892300042781160094923416022957174068186045700126419962221695787223531551516736022204361620701949175184387886546943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P04LogY) * q11EdgeS002G026082P04LogP6) / ((1 : Rat) - (q11EdgeS002G026082P04LogY ^ 2))))) + ((q11EdgeS002G026082P04LogK : Rat) * L2.lo))) = N3.frac (1101113518703) 1099511627776 := root129_rdn_cert (1101113518703 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2466801994160997173165309193598006017509642777573961243774830681134082492904211860177348855584704560247500275159109723820143424737232968118024225007075328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1101113520634 : Int)-1) * 2466801994160997173165309193598006017509642777573961243774830681134082492904211860177348855584704560247500275159109723820143424737232968118024225007075328000000000000000000000 < (2470395910219957529936530940015131404173604496040990246284847492000054259559226128629314447621374689290471411193886752503984601065672851586338020519166645035950839474506818833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1997951584089025157921953804694237694615929630792436475875809918281166774093753882024453873277369990098708548316124148335484881232282082464532741769854926528668829883362705407 rfl
  have hInt119 : (2470395910219957529936530940015131404173604496040990246284847492000054259559226128629314447621374689290471411193886752503984601065672851586338020519166645035950839474506818833 : Int) * 1099511627776 ≤ (1101113520634 : Int) * 2466801994160997173165309193598006017509642777573961243774830681134082492904211860177348855584704560247500275159109723820143424737232968118024225007075328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468850410071972015243355388903768322893713146781524767899020762852915718810457978152894982307334570148791726842985575484658543504950885653491483237220401471331170116637294592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P04LogY) * q11EdgeS002G026082P04LogP6) / ((1 : Rat) - (q11EdgeS002G026082P04LogY ^ 2))))) + ((q11EdgeS002G026082P04LogUp - q11EdgeS002G026082P04LogDown) / q11EdgeS002G026082P04LogDown)) + ((q11EdgeS002G026082P04LogK : Rat) * L2.hi))) = N3.frac (1101113520634) 1099511627776 := root129_rup_cert (1101113520634 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G026082P04LogPositive.lo = N3.frac (1101113518703) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G026082P04LogPositive.hi = N3.frac (550556760317) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1101113518703 : Int) * 1099511627776 = (1101113518703 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G026082P04LogY) * q11EdgeS002G026082P04LogP6) / ((1 : Rat) - (q11EdgeS002G026082P04LogY ^ 2))))) + ((q11EdgeS002G026082P04LogK : Rat) * L2.lo))) = q11EdgeS002G026082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1101113520634 : Int) * 549755813888 = (550556760317 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G026082P04LogY * q11EdgeS002G026082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G026082P04LogY) * q11EdgeS002G026082P04LogP6) / ((1 : Rat) - (q11EdgeS002G026082P04LogY ^ 2))))) + ((q11EdgeS002G026082P04LogUp - q11EdgeS002G026082P04LogDown) / q11EdgeS002G026082P04LogDown)) + ((q11EdgeS002G026082P04LogK : Rat) * L2.hi))) = q11EdgeS002G026082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G026082P04LogValue : QI := ⟨((1101113518703 : Rat) / 1099511627776), ((550556760317 : Rat) / 549755813888)⟩
theorem q11EdgeS002G026082P04LogValue_exact : logI q11EdgeS002G026082P04LogArgument = q11EdgeS002G026082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G026082P04LogArgument q11EdgeS002G026082P04LogK q11EdgeS002G026082P04LogPositive q11EdgeS002G026082P04LogValue q11EdgeS002G026082P04LogK_exact q11EdgeS002G026082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P04LogArgument = N3.frac (68971426565315789306028986142810010313874041) (25336230298277698684051810035956376025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25336230298277698684051810035956376025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25336230298277698684051810035956376024999999 rfl
  have hInt7 : (0 : Int) * 25336230298277698684051810035956376025000000 < (68971426565315789306028986142810010313874041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68971426565315789306028986142810010313874040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G026082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P04LogPositive.lo = N3.frac (1101113518703) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G026082P04LogPositive.hi = N3.frac (550556760317) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G026082P04LogValue.lo = N3.frac (1101113518703) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G026082P04LogValue.hi = N3.frac (550556760317) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1101113518703 : Int) * 1099511627776 = (1101113518703 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G026082P04LogPositive.lo = q11EdgeS002G026082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (550556760317 : Int) * 549755813888 = (550556760317 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G026082P04LogPositive.hi = q11EdgeS002G026082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G026082P04AtanMagnitude : Rat := ((8251833638238215399179 : Rat) / 937373016550000000000)
def q11EdgeS002G026082P04AtanReduced : Rat := ((937373016550000000000 : Rat) / 8251833638238215399179)
def q11EdgeS002G026082P04AtanRatio : Rat := ((937373016550000000000 : Rat) / 8251833638238215399179)
def q11EdgeS002G026082P04AtanDown : Rat := ((124899819415 : Rat) / 1099511627776)
def q11EdgeS002G026082P04AtanUp : Rat := ((15612477427 : Rat) / 137438953472)
def q11EdgeS002G026082P04AtanIndex : Nat := 0
theorem q11EdgeS002G026082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G026082P04AtanArgument = q11EdgeS002G026082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G026082P04AtanArgument = N3.frac (8251833638238215399179) (937373016550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (0 : Int) * 937373016550000000000 ≤ (8251833638238215399179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8251833638238215399179 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G026082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G026082P04AtanMagnitude = N3.frac (8251833638238215399179) (937373016550000000000) := rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8251833638238215399179 : Int) * 937373016550000000000 = (8251833638238215399179 : Int) * 937373016550000000000 := rfl
  have hBridge11 : q11EdgeS002G026082P04AtanArgument = q11EdgeS002G026082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G026082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G026082P04AtanMagnitude = q11EdgeS002G026082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G026082P04AtanMagnitude = N3.frac (8251833638238215399179) (937373016550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt5 : (1 : Int) * 937373016550000000000 < (8251833638238215399179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7314460621688215399178 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G026082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (937373016550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8251833638238215399179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8251833638238215399179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 937373016550000000000 * (8251833638238215399179 : Int) = (937373016550000000000 : Int) * 1 * (8251833638238215399179 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G026082P04AtanMagnitude) = N3.frac (937373016550000000000) (8251833638238215399179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G026082P04AtanReduced = N3.frac (937373016550000000000) (8251833638238215399179) := rfl
  have hInt14 : (8251833638238215399179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8251833638238215399179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (937373016550000000000 : Int) * 8251833638238215399179 = (937373016550000000000 : Int) * 8251833638238215399179 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G026082P04AtanMagnitude) = q11EdgeS002G026082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G026082P04AtanIndex_exact : atIdx q11EdgeS002G026082P04AtanReduced = q11EdgeS002G026082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G026082P04AtanReduced = N3.frac (937373016550000000000) (8251833638238215399179) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8251833638238215399179 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8251833638238215399178 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (937373016550000000000 : Int) * 8 < (1 : Int) * 8251833638238215399179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752849505838215399178 rfl
  have hBridge13 : q11EdgeS002G026082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G026082P04AtanIndex]
theorem q11EdgeS002G026082P04AtanRatio_exact : (q11EdgeS002G026082P04AtanReduced - (q11EdgeS002G026082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G026082P04AtanReduced * ((q11EdgeS002G026082P04AtanIndex : Rat) / 4)) = q11EdgeS002G026082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G026082P04AtanReduced = N3.frac (937373016550000000000) (8251833638238215399179) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G026082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G026082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G026082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G026082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8251833638238215399179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8251833638238215399179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((937373016550000000000 : Int) * 1 - (0 : Int) * 8251833638238215399179) * (8251833638238215399179 : Int) = (937373016550000000000 : Int) * 8251833638238215399179 * 1 := rfl
  have hBridge16 : (q11EdgeS002G026082P04AtanReduced - ((q11EdgeS002G026082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (937373016550000000000) (8251833638238215399179) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8251833638238215399179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (937373016550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8251833638238215399179 * 1 := rfl
  have hBridge22 : (q11EdgeS002G026082P04AtanReduced * ((q11EdgeS002G026082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G026082P04AtanReduced * ((q11EdgeS002G026082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8251833638238215399179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8251833638238215399179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (937373016550000000000 : Int) * 1 * (8251833638238215399179 : Int) = (937373016550000000000 : Int) * 8251833638238215399179 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P04AtanReduced - ((q11EdgeS002G026082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P04AtanReduced * ((q11EdgeS002G026082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (937373016550000000000) (8251833638238215399179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G026082P04AtanRatio = N3.frac (937373016550000000000) (8251833638238215399179) := rfl
  have hInt35 : (8251833638238215399179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8251833638238215399179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (937373016550000000000 : Int) * 8251833638238215399179 = (937373016550000000000 : Int) * 8251833638238215399179 := rfl
  have hBridge38 : ((q11EdgeS002G026082P04AtanReduced - ((q11EdgeS002G026082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G026082P04AtanReduced * ((q11EdgeS002G026082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G026082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G026082P04AtanDown_exact : rdn q11EdgeS002G026082P04AtanRatio = q11EdgeS002G026082P04AtanDown := by
  have hBridge1 : q11EdgeS002G026082P04AtanRatio = N3.frac (937373016550000000000) (8251833638238215399179) := rfl
  have hInt2 : 0 < (8251833638238215399179 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (124899819415 : Int) * 8251833638238215399179 ≤ (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1614345583470760739715 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 < ((124899819415 : Int)+1) * 8251833638238215399179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6637488054767454659463 rfl
  have hBridge5 : (rdn q11EdgeS002G026082P04AtanRatio) = N3.frac (124899819415) 1099511627776 := root129_rdn_cert (124899819415 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124899819415 : Int) * 1099511627776 = (124899819415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G026082P04AtanRatio) = q11EdgeS002G026082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G026082P04AtanUp_exact : rup q11EdgeS002G026082P04AtanRatio = q11EdgeS002G026082P04AtanUp := by
  have hBridge1 : q11EdgeS002G026082P04AtanRatio = N3.frac (937373016550000000000) (8251833638238215399179) := rfl
  have hInt2 : 0 < (8251833638238215399179 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((124899819416 : Int)-1) * 8251833638238215399179 < (937373016550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1614345583470760739714 rfl
  have hInt4 : (937373016550000000000 : Int) * 1099511627776 ≤ (124899819416 : Int) * 8251833638238215399179 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6637488054767454659464 rfl
  have hBridge5 : (rup q11EdgeS002G026082P04AtanRatio) = N3.frac (124899819416) 1099511627776 := root129_rup_cert (124899819416 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G026082P04AtanUp = N3.frac (15612477427) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (124899819416 : Int) * 137438953472 = (15612477427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G026082P04AtanRatio) = q11EdgeS002G026082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G026082P04AtanH0 : Rat := ((254551570151656263906336943975894104751956463836591188916708643317417009563703061546775487302628284336806882150919700853799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS002G026082P04AtanH1 : Rat := ((69946809922256713741970250350883648340648010656997763893647913481596960524071343613691816744698953 : Rat) / (99 * 2 ^ 320))
def q11EdgeS002G026082P04AtanH2 : Rat := ((173321628269638655595804202597332750878282543778706361005308160175684473699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G026082P04AtanH3 : Rat := ((143251835280529991172787945634864843159007188160799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G026082P04AtanH4 : Rat := ((13157784331751824423287911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G026082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G026082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G026082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G026082P04AtanP1 : Rat := ((15599964889899610942225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G026082P04AtanP2 : Rat := ((243358904566100580546749714923420952287950625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G026082P04AtanP3 : Rat := ((3796390366875599169607365573935907196162482834373675656270527640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G026082P04AtanP4 : Rat := ((59223556431612449991711330067519395523765677129794431630520554854128084615905562437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G026082P04AtanP5 : Rat := ((923885400988142508929323424989876692579497424563700717406681178776887576136499788603040323468634978197744140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G026082P04AtanP6 : Rat := ((14412579817705846460716679240877785706966513746957665679277049184855711066179360478984404404800602774537376585726543454342129150390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G026082P04AtanH6_exact : hsum (-q11EdgeS002G026082P04AtanDown ^ 2) 6 0 = q11EdgeS002G026082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124899819415 : Int) * (124899819415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04AtanDown ^ 2) = (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) := pow_two q11EdgeS002G026082P04AtanDown
  have hBridge8 : (q11EdgeS002G026082P04AtanDown ^ 2) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P04AtanDown ^ 2)) = N3.frac (-15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G026082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G026082P04AtanH5_exact : hsum (-q11EdgeS002G026082P04AtanDown ^ 2) 5 1 = q11EdgeS002G026082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124899819415 : Int) * (124899819415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04AtanDown ^ 2) = (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) := pow_two q11EdgeS002G026082P04AtanDown
  have hBridge8 : (q11EdgeS002G026082P04AtanDown ^ 2) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P04AtanDown ^ 2)) = N3.frac (-15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15599964889899610942225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH6)) = q11EdgeS002G026082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P04AtanDown ^ 2) 5 0 q11EdgeS002G026082P04AtanH6 q11EdgeS002G026082P04AtanH5 q11EdgeS002G026082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4f9dd9e461e73fee : q11EdgeS002G026082P04AtanH4 = N3.frac (13157784331751824423287911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanH4_exact : hsum (-q11EdgeS002G026082P04AtanDown ^ 2) 4 2 = q11EdgeS002G026082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124899819415 : Int) * (124899819415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04AtanDown ^ 2) = (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) := pow_two q11EdgeS002G026082P04AtanDown
  have hBridge8 : (q11EdgeS002G026082P04AtanDown ^ 2) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P04AtanDown ^ 2)) = N3.frac (-15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P04AtanH4 = N3.frac (13157784331751824423287911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f9dd9e461e73fee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15599964889899610942225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15599964889899610942225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH5) = N3.frac (-15599964889899610942225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15599964889899610942225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13157784331751824423287911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH5)) = N3.frac (13157784331751824423287911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13157784331751824423287911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13157784331751824423287911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH5)) = q11EdgeS002G026082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P04AtanDown ^ 2) 4 1 q11EdgeS002G026082P04AtanH5 q11EdgeS002G026082P04AtanH4 q11EdgeS002G026082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b05aeb7e7cf811f3 : q11EdgeS002G026082P04AtanH3 = N3.frac (143251835280529991172787945634864843159007188160799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanH3_exact : hsum (-q11EdgeS002G026082P04AtanDown ^ 2) 3 3 = q11EdgeS002G026082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124899819415 : Int) * (124899819415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04AtanDown ^ 2) = (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) := pow_two q11EdgeS002G026082P04AtanDown
  have hBridge8 : (q11EdgeS002G026082P04AtanDown ^ 2) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P04AtanDown ^ 2)) = N3.frac (-15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P04AtanH3 = N3.frac (143251835280529991172787945634864843159007188160799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b05aeb7e7cf811f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P04AtanH4 = N3.frac (13157784331751824423287911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f9dd9e461e73fee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15599964889899610942225 : Int) * (13157784331751824423287911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-205260973604199675625264686292453683847161941975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH4) = N3.frac (-205260973604199675625264686292453683847161941975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-205260973604199675625264686292453683847161941975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143251835280529991172787945634864843159007188160799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH4)) = N3.frac (143251835280529991172787945634864843159007188160799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143251835280529991172787945634864843159007188160799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143251835280529991172787945634864843159007188160799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH4)) = q11EdgeS002G026082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P04AtanDown ^ 2) 3 2 q11EdgeS002G026082P04AtanH4 q11EdgeS002G026082P04AtanH3 q11EdgeS002G026082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a0d25054e7775cb : q11EdgeS002G026082P04AtanH2 = N3.frac (173321628269638655595804202597332750878282543778706361005308160175684473699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanH2_exact : hsum (-q11EdgeS002G026082P04AtanDown ^ 2) 2 4 = q11EdgeS002G026082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124899819415 : Int) * (124899819415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04AtanDown ^ 2) = (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) := pow_two q11EdgeS002G026082P04AtanDown
  have hBridge8 : (q11EdgeS002G026082P04AtanDown ^ 2) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P04AtanDown ^ 2)) = N3.frac (-15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P04AtanH2 = N3.frac (173321628269638655595804202597332750878282543778706361005308160175684473699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a0d25054e7775cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P04AtanH3 = N3.frac (143251835280529991172787945634864843159007188160799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b05aeb7e7cf811f3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15599964889899610942225 : Int) * (143251835280529991172787945634864843159007188160799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-319246228684278606588449995243236437727672402395983169746170750456976825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH3) = N3.frac (-319246228684278606588449995243236437727672402395983169746170750456976825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-319246228684278606588449995243236437727672402395983169746170750456976825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173321628269638655595804202597332750878282543778706361005308160175684473699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH3)) = N3.frac (173321628269638655595804202597332750878282543778706361005308160175684473699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173321628269638655595804202597332750878282543778706361005308160175684473699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173321628269638655595804202597332750878282543778706361005308160175684473699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH3)) = q11EdgeS002G026082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P04AtanDown ^ 2) 2 3 q11EdgeS002G026082P04AtanH3 q11EdgeS002G026082P04AtanH2 q11EdgeS002G026082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_182d06938aa04cae : q11EdgeS002G026082P04AtanH1 = N3.frac (69946809922256713741970250350883648340648010656997763893647913481596960524071343613691816744698953) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanH1_exact : hsum (-q11EdgeS002G026082P04AtanDown ^ 2) 1 5 = q11EdgeS002G026082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124899819415 : Int) * (124899819415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04AtanDown ^ 2) = (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) := pow_two q11EdgeS002G026082P04AtanDown
  have hBridge8 : (q11EdgeS002G026082P04AtanDown ^ 2) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P04AtanDown ^ 2)) = N3.frac (-15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P04AtanH1 = N3.frac (69946809922256713741970250350883648340648010656997763893647913481596960524071343613691816744698953) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_182d06938aa04cae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P04AtanH2 = N3.frac (173321628269638655595804202597332750878282543778706361005308160175684473699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a0d25054e7775cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15599964889899610942225 : Int) * (173321628269638655595804202597332750878282543778706361005308160175684473699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-540762263133318977065465952711571441241238580771777514604459576536290426689794537065932124208055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH2) = N3.frac (-540762263133318977065465952711571441241238580771777514604459576536290426689794537065932124208055) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-540762263133318977065465952711571441241238580771777514604459576536290426689794537065932124208055 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (69946809922256713741970250350883648340648010656997763893647913481596960524071343613691816744698953 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH2)) = N3.frac (69946809922256713741970250350883648340648010656997763893647913481596960524071343613691816744698953) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (69946809922256713741970250350883648340648010656997763893647913481596960524071343613691816744698953 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (69946809922256713741970250350883648340648010656997763893647913481596960524071343613691816744698953 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH2)) = q11EdgeS002G026082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P04AtanDown ^ 2) 1 4 q11EdgeS002G026082P04AtanH2 q11EdgeS002G026082P04AtanH1 q11EdgeS002G026082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_12668f7dc00698ad : q11EdgeS002G026082P04AtanH0 = N3.frac (254551570151656263906336943975894104751956463836591188916708643317417009563703061546775487302628284336806882150919700853799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanH0_exact : hsum (-q11EdgeS002G026082P04AtanDown ^ 2) 0 6 = q11EdgeS002G026082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (124899819415 : Int) * (124899819415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G026082P04AtanDown ^ 2) = (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) := pow_two q11EdgeS002G026082P04AtanDown
  have hBridge8 : (q11EdgeS002G026082P04AtanDown ^ 2) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G026082P04AtanDown ^ 2)) = N3.frac (-15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G026082P04AtanH0 = N3.frac (254551570151656263906336943975894104751956463836591188916708643317417009563703061546775487302628284336806882150919700853799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_12668f7dc00698ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G026082P04AtanH1 = N3.frac (69946809922256713741970250350883648340648010656997763893647913481596960524071343613691816744698953) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_182d06938aa04cae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15599964889899610942225 : Int) * (69946809922256713741970250350883648340648010656997763893647913481596960524071343613691816744698953 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-1091167778947686469599054052404070806684409653501938853526632980107105015964216721559402672105360975347531874382300990425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH1) = N3.frac (-1091167778947686469599054052404070806684409653501938853526632980107105015964216721559402672105360975347531874382300990425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-1091167778947686469599054052404070806684409653501938853526632980107105015964216721559402672105360975347531874382300990425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (254551570151656263906336943975894104751956463836591188916708643317417009563703061546775487302628284336806882150919700853799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH1)) = N3.frac (254551570151656263906336943975894104751956463836591188916708643317417009563703061546775487302628284336806882150919700853799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (254551570151656263906336943975894104751956463836591188916708643317417009563703061546775487302628284336806882150919700853799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (254551570151656263906336943975894104751956463836591188916708643317417009563703061546775487302628284336806882150919700853799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G026082P04AtanDown ^ 2)) * q11EdgeS002G026082P04AtanH1)) = q11EdgeS002G026082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G026082P04AtanDown ^ 2) 0 5 q11EdgeS002G026082P04AtanH1 q11EdgeS002G026082P04AtanH0 q11EdgeS002G026082P04AtanH1_exact hBridge33
theorem q11EdgeS002G026082P04AtanP0_exact : (q11EdgeS002G026082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G026082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G026082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G026082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1896b690c5442a39 : q11EdgeS002G026082P04AtanP1 = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanP1_exact : (q11EdgeS002G026082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G026082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G026082P04AtanP1 = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1896b690c5442a39
  have hBridge2 : q11EdgeS002G026082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124899819415 : Int) * (124899819415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P04AtanDown ^ 2) = (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) := pow_two q11EdgeS002G026082P04AtanDown
  have hBridge10 : (q11EdgeS002G026082P04AtanDown ^ 2) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15599964889899610942225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P04AtanP0 * (q11EdgeS002G026082P04AtanDown ^ 2)) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15599964889899610942225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15599964889899610942225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P04AtanP0 * (q11EdgeS002G026082P04AtanDown ^ 2)) = q11EdgeS002G026082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P04AtanDown ^ 2) 0 q11EdgeS002G026082P04AtanP0 q11EdgeS002G026082P04AtanP1 q11EdgeS002G026082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_acf59782c8334dea : q11EdgeS002G026082P04AtanP2 = N3.frac (243358904566100580546749714923420952287950625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanP2_exact : (q11EdgeS002G026082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G026082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G026082P04AtanP2 = N3.frac (243358904566100580546749714923420952287950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acf59782c8334dea
  have hBridge2 : q11EdgeS002G026082P04AtanP1 = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1896b690c5442a39
  have hBridge3 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124899819415 : Int) * (124899819415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P04AtanDown ^ 2) = (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) := pow_two q11EdgeS002G026082P04AtanDown
  have hBridge10 : (q11EdgeS002G026082P04AtanDown ^ 2) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15599964889899610942225 : Int) * (15599964889899610942225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (243358904566100580546749714923420952287950625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P04AtanP1 * (q11EdgeS002G026082P04AtanDown ^ 2)) = N3.frac (243358904566100580546749714923420952287950625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (243358904566100580546749714923420952287950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (243358904566100580546749714923420952287950625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P04AtanP1 * (q11EdgeS002G026082P04AtanDown ^ 2)) = q11EdgeS002G026082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P04AtanDown ^ 2) 1 q11EdgeS002G026082P04AtanP1 q11EdgeS002G026082P04AtanP2 q11EdgeS002G026082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_448b0fc5c9296d9b : q11EdgeS002G026082P04AtanP3 = N3.frac (3796390366875599169607365573935907196162482834373675656270527640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanP3_exact : (q11EdgeS002G026082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G026082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G026082P04AtanP3 = N3.frac (3796390366875599169607365573935907196162482834373675656270527640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_448b0fc5c9296d9b
  have hBridge2 : q11EdgeS002G026082P04AtanP2 = N3.frac (243358904566100580546749714923420952287950625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acf59782c8334dea
  have hBridge3 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124899819415 : Int) * (124899819415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P04AtanDown ^ 2) = (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) := pow_two q11EdgeS002G026082P04AtanDown
  have hBridge10 : (q11EdgeS002G026082P04AtanDown ^ 2) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (243358904566100580546749714923420952287950625 : Int) * (15599964889899610942225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3796390366875599169607365573935907196162482834373675656270527640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P04AtanP2 * (q11EdgeS002G026082P04AtanDown ^ 2)) = N3.frac (3796390366875599169607365573935907196162482834373675656270527640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3796390366875599169607365573935907196162482834373675656270527640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3796390366875599169607365573935907196162482834373675656270527640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P04AtanP2 * (q11EdgeS002G026082P04AtanDown ^ 2)) = q11EdgeS002G026082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P04AtanDown ^ 2) 2 q11EdgeS002G026082P04AtanP2 q11EdgeS002G026082P04AtanP3 q11EdgeS002G026082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff9a8dcd3dd6eea7 : q11EdgeS002G026082P04AtanP4 = N3.frac (59223556431612449991711330067519395523765677129794431630520554854128084615905562437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanP4_exact : (q11EdgeS002G026082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G026082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G026082P04AtanP4 = N3.frac (59223556431612449991711330067519395523765677129794431630520554854128084615905562437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff9a8dcd3dd6eea7
  have hBridge2 : q11EdgeS002G026082P04AtanP3 = N3.frac (3796390366875599169607365573935907196162482834373675656270527640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_448b0fc5c9296d9b
  have hBridge3 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124899819415 : Int) * (124899819415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P04AtanDown ^ 2) = (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) := pow_two q11EdgeS002G026082P04AtanDown
  have hBridge10 : (q11EdgeS002G026082P04AtanDown ^ 2) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3796390366875599169607365573935907196162482834373675656270527640625 : Int) * (15599964889899610942225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (59223556431612449991711330067519395523765677129794431630520554854128084615905562437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P04AtanP3 * (q11EdgeS002G026082P04AtanDown ^ 2)) = N3.frac (59223556431612449991711330067519395523765677129794431630520554854128084615905562437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59223556431612449991711330067519395523765677129794431630520554854128084615905562437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (59223556431612449991711330067519395523765677129794431630520554854128084615905562437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P04AtanP3 * (q11EdgeS002G026082P04AtanDown ^ 2)) = q11EdgeS002G026082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P04AtanDown ^ 2) 3 q11EdgeS002G026082P04AtanP3 q11EdgeS002G026082P04AtanP4 q11EdgeS002G026082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0a3b25ec6fe35855 : q11EdgeS002G026082P04AtanP5 = N3.frac (923885400988142508929323424989876692579497424563700717406681178776887576136499788603040323468634978197744140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanP5_exact : (q11EdgeS002G026082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G026082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G026082P04AtanP5 = N3.frac (923885400988142508929323424989876692579497424563700717406681178776887576136499788603040323468634978197744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a3b25ec6fe35855
  have hBridge2 : q11EdgeS002G026082P04AtanP4 = N3.frac (59223556431612449991711330067519395523765677129794431630520554854128084615905562437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ff9a8dcd3dd6eea7
  have hBridge3 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124899819415 : Int) * (124899819415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P04AtanDown ^ 2) = (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) := pow_two q11EdgeS002G026082P04AtanDown
  have hBridge10 : (q11EdgeS002G026082P04AtanDown ^ 2) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59223556431612449991711330067519395523765677129794431630520554854128084615905562437890625 : Int) * (15599964889899610942225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (923885400988142508929323424989876692579497424563700717406681178776887576136499788603040323468634978197744140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P04AtanP4 * (q11EdgeS002G026082P04AtanDown ^ 2)) = N3.frac (923885400988142508929323424989876692579497424563700717406681178776887576136499788603040323468634978197744140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (923885400988142508929323424989876692579497424563700717406681178776887576136499788603040323468634978197744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (923885400988142508929323424989876692579497424563700717406681178776887576136499788603040323468634978197744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P04AtanP4 * (q11EdgeS002G026082P04AtanDown ^ 2)) = q11EdgeS002G026082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P04AtanDown ^ 2) 4 q11EdgeS002G026082P04AtanP4 q11EdgeS002G026082P04AtanP5 q11EdgeS002G026082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9ca7d5e96f99162d : q11EdgeS002G026082P04AtanP6 = N3.frac (14412579817705846460716679240877785706966513746957665679277049184855711066179360478984404404800602774537376585726543454342129150390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanP6_exact : (q11EdgeS002G026082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G026082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G026082P04AtanP6 = N3.frac (14412579817705846460716679240877785706966513746957665679277049184855711066179360478984404404800602774537376585726543454342129150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ca7d5e96f99162d
  have hBridge2 : q11EdgeS002G026082P04AtanP5 = N3.frac (923885400988142508929323424989876692579497424563700717406681178776887576136499788603040323468634978197744140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0a3b25ec6fe35855
  have hBridge3 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (124899819415 : Int) * (124899819415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15599964889899610942225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G026082P04AtanDown ^ 2) = (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanDown) := pow_two q11EdgeS002G026082P04AtanDown
  have hBridge10 : (q11EdgeS002G026082P04AtanDown ^ 2) = N3.frac (15599964889899610942225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (923885400988142508929323424989876692579497424563700717406681178776887576136499788603040323468634978197744140625 : Int) * (15599964889899610942225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14412579817705846460716679240877785706966513746957665679277049184855711066179360478984404404800602774537376585726543454342129150390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G026082P04AtanP5 * (q11EdgeS002G026082P04AtanDown ^ 2)) = N3.frac (14412579817705846460716679240877785706966513746957665679277049184855711066179360478984404404800602774537376585726543454342129150390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14412579817705846460716679240877785706966513746957665679277049184855711066179360478984404404800602774537376585726543454342129150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14412579817705846460716679240877785706966513746957665679277049184855711066179360478984404404800602774537376585726543454342129150390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G026082P04AtanP5 * (q11EdgeS002G026082P04AtanDown ^ 2)) = q11EdgeS002G026082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G026082P04AtanDown ^ 2) 5 q11EdgeS002G026082P04AtanP5 q11EdgeS002G026082P04AtanP6 q11EdgeS002G026082P04AtanP5_exact hBridge19
def q11EdgeS002G026082P04AtanSeries : QI := ⟨((499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355 : Rat) / (1287 * 2 ^ 520)), ((499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS002G026082P04AtanShifted : QI := ⟨((499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355 : Rat) / (1287 * 2 ^ 520)), ((499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS002G026082P04AtanPositive : QI := ⟨((614101563074607145457733847081156346146492800991632474644821210800704113205752535207710851877805634222928232152819084858134852769043169523559012976599539462247285657420968651 : Rat) / (122737884521484375 * 2 ^ 520)), ((614101563075024293654184866728190031063768569802980254419459840445504982786827360948359118951891462014607014914215898710211027497940682787898340074925427396381669520491138357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G026082P04AtanValue : QI := ⟨((25042845633 : Rat) / 17179869184), ((801371060257 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_eb09f42b4aaf12f8 : q11EdgeS002G026082P04AtanSeries.lo = N3.frac (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c768fa1ef26ca82c : q11EdgeS002G026082P04AtanSeries.hi = N3.frac (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanSeries_exact : atser q11EdgeS002G026082P04AtanRatio = q11EdgeS002G026082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G026082P04AtanRatio q11EdgeS002G026082P04AtanDown q11EdgeS002G026082P04AtanUp q11EdgeS002G026082P04AtanH0 q11EdgeS002G026082P04AtanP6 q11EdgeS002G026082P04AtanSeries
    q11EdgeS002G026082P04AtanDown_exact q11EdgeS002G026082P04AtanUp_exact q11EdgeS002G026082P04AtanH0_exact q11EdgeS002G026082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P04AtanDown = N3.frac (124899819415) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G026082P04AtanUp = N3.frac (15612477427) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G026082P04AtanH0 = N3.frac (254551570151656263906336943975894104751956463836591188916708643317417009563703061546775487302628284336806882150919700853799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_12668f7dc00698ad
  have hBridge7 : q11EdgeS002G026082P04AtanP6 = N3.frac (14412579817705846460716679240877785706966513746957665679277049184855711066179360478984404404800602774537376585726543454342129150390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9ca7d5e96f99162d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (124899819415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124899819415 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G026082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (124899819415 : Int) * (254551570151656263906336943975894104751956463836591188916708643317417009563703061546775487302628284336806882150919700853799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (31793445143746571525055066776732145796682455701132217564877059026515031018755840325874888939646898168538452618379057412805316416707585 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanH0) = N3.frac (31793445143746571525055066776732145796682455701132217564877059026515031018755840325874888939646898168538452618379057412805316416707585) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (124899819415 : Int) * (14412579817705846460716679240877785706966513746957665679277049184855711066179360478984404404800602774537376585726543454342129150390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1800128616535733842533230128664114720885185674447127448991646750942551264997219237825340012760925845622866295725094544019482228510396439208984375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanP6) = N3.frac (1800128616535733842533230128664114720885185674447127448991646750942551264997219237825340012760925845622866295725094544019482228510396439208984375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1800128616535733842533230128664114720885185674447127448991646750942551264997219237825340012760925845622866295725094544019482228510396439208984375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1800128616535733842533230128664114720885185674447127448991646750942551264997219237825340012760925845622866295725094544019482228510396439208984375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanP6) / (13 : Rat)) = N3.frac (1800128616535733842533230128664114720885185674447127448991646750942551264997219237825340012760925845622866295725094544019482228510396439208984375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((31793445143746571525055066776732145796682455701132217564877059026515031018755840325874888939646898168538452618379057412805316416707585 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1800128616535733842533230128664114720885185674447127448991646750942551264997219237825340012760925845622866295725094544019482228510396439208984375 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanH0) - ((q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanP6) / (13 : Rat))) = N3.frac (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((31793445143746571525055066776732145796682455701132217564877059026515031018755840325874888939646898168538452618379057412805316416707585 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1800128616535733842533230128664114720885185674447127448991646750942551264997219237825340012760925845622866295725094544019482228510396439208984375 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (499666917474273696301809068466388216874275539838905366105492363041272018637861220159881845236502267356657814682237285875982210141926893670117812869087601537605 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanH0) + ((q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanP6) / (13 : Rat))) = N3.frac (499666917474273696301809068466388216874275539838905366105492363041272018637861220159881845236502267356657814682237285875982210141926893670117812869087601537605) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15612477427 : Int) * 1099511627776 - (124899819415 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G026082P04AtanUp - q11EdgeS002G026082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((499666917474273696301809068466388216874275539838905366105492363041272018637861220159881845236502267356657814682237285875982210141926893670117812869087601537605 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanH0) + ((q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P04AtanUp - q11EdgeS002G026082P04AtanDown)) = N3.frac (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G026082P04AtanSeries.lo = N3.frac (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb09f42b4aaf12f8
  have hBridge52 : q11EdgeS002G026082P04AtanSeries.hi = N3.frac (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c768fa1ef26ca82c
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanH0) - ((q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanP6) / (13 : Rat))) = q11EdgeS002G026082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanH0) + ((q11EdgeS002G026082P04AtanDown * q11EdgeS002G026082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G026082P04AtanUp - q11EdgeS002G026082P04AtanDown)) = q11EdgeS002G026082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ea5799ee5e7bf8b1 : q11EdgeS002G026082P04AtanShifted.lo = N3.frac (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4c32d47f170c3680 : q11EdgeS002G026082P04AtanShifted.hi = N3.frac (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanShifted_exact : atanS q11EdgeS002G026082P04AtanReduced = q11EdgeS002G026082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G026082P04AtanReduced q11EdgeS002G026082P04AtanRatio q11EdgeS002G026082P04AtanIndex q11EdgeS002G026082P04AtanSeries q11EdgeS002G026082P04AtanShifted
    q11EdgeS002G026082P04AtanIndex_exact q11EdgeS002G026082P04AtanRatio_exact q11EdgeS002G026082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P04AtanSeries.lo = N3.frac (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb09f42b4aaf12f8
  have hBridge5 : q11EdgeS002G026082P04AtanSeries.hi = N3.frac (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c768fa1ef26ca82c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G026082P04AtanSeries.lo) = N3.frac (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G026082P04AtanSeries.hi) = N3.frac (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G026082P04AtanShifted.lo = N3.frac (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea5799ee5e7bf8b1
  have hBridge17 : q11EdgeS002G026082P04AtanShifted.hi = N3.frac (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c32d47f170c3680
  have hInt18 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G026082P04AtanSeries.lo) = q11EdgeS002G026082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G026082P04AtanSeries.hi) = q11EdgeS002G026082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G026082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_eecba4899f142eed : q11EdgeS002G026082P04AtanPositive.lo = N3.frac (614101563074607145457733847081156346146492800991632474644821210800704113205752535207710851877805634222928232152819084858134852769043169523559012976599539462247285657420968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f65a862f4a1c1cd : q11EdgeS002G026082P04AtanPositive.hi = N3.frac (614101563075024293654184866728190031063768569802980254419459840445504982786827360948359118951891462014607014914215898710211027497940682787898340074925427396381669520491138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G026082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G026082P04AtanPositive_exact : atanP q11EdgeS002G026082P04AtanMagnitude = q11EdgeS002G026082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G026082P04AtanMagnitude q11EdgeS002G026082P04AtanReduced q11EdgeS002G026082P04AtanShifted q11EdgeS002G026082P04AtanPositive
    q11EdgeS002G026082P04AtanReduced_exact q11EdgeS002G026082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P04AtanMagnitude = N3.frac (8251833638238215399179) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (1 : Int) * 937373016550000000000 < (8251833638238215399179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7314460621688215399178 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G026082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G026082P04AtanShifted.lo = N3.frac (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea5799ee5e7bf8b1
  have hBridge24 : q11EdgeS002G026082P04AtanShifted.hi = N3.frac (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4c32d47f170c3680
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (499666917478291386686065750468176332509019344874403811915102180912427753644899073587742883589597101311300528849119983136335460465593335214817056892276796994117 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (614101563074607145457733847081156346146492800991632474644821210800704113205752535207710851877805634222928232152819084858134852769043169523559012976599539462247285657420968651 : Int) * 100000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P04AtanShifted.hi) = N3.frac (614101563074607145457733847081156346146492800991632474644821210800704113205752535207710851877805634222928232152819084858134852769043169523559012976599539462247285657420968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (499666917473917270835734993165566637308800045124170099341951831806371672581174595009412395827412850034131151364803958349428641422211036188872754374124222631355 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (614101563075024293654184866728190031063768569802980254419459840445504982786827360948359118951891462014607014914215898710211027497940682787898340074925427396381669520491138357 : Int) * 200000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P04AtanShifted.lo) = N3.frac (614101563075024293654184866728190031063768569802980254419459840445504982786827360948359118951891462014607014914215898710211027497940682787898340074925427396381669520491138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G026082P04AtanPositive.lo = N3.frac (614101563074607145457733847081156346146492800991632474644821210800704113205752535207710851877805634222928232152819084858134852769043169523559012976599539462247285657420968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eecba4899f142eed
  have hBridge46 : q11EdgeS002G026082P04AtanPositive.hi = N3.frac (614101563075024293654184866728190031063768569802980254419459840445504982786827360948359118951891462014607014914215898710211027497940682787898340074925427396381669520491138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f65a862f4a1c1cd
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (614101563074607145457733847081156346146492800991632474644821210800704113205752535207710851877805634222928232152819084858134852769043169523559012976599539462247285657420968651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (614101563074607145457733847081156346146492800991632474644821210800704113205752535207710851877805634222928232152819084858134852769043169523559012976599539462247285657420968651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G026082P04AtanShifted.hi) = q11EdgeS002G026082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (614101563075024293654184866728190031063768569802980254419459840445504982786827360948359118951891462014607014914215898710211027497940682787898340074925427396381669520491138357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (614101563075024293654184866728190031063768569802980254419459840445504982786827360948359118951891462014607014914215898710211027497940682787898340074925427396381669520491138357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G026082P04AtanShifted.lo) = q11EdgeS002G026082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G026082P04AtanValue_exact : atanI q11EdgeS002G026082P04AtanArgument = q11EdgeS002G026082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G026082P04AtanArgument q11EdgeS002G026082P04AtanMagnitude q11EdgeS002G026082P04AtanPositive q11EdgeS002G026082P04AtanValue
    q11EdgeS002G026082P04AtanMagnitude_exact q11EdgeS002G026082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P04AtanArgument = N3.frac (8251833638238215399179) (937373016550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (937373016550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 937373016549999999999 rfl
  have hInt7 : (0 : Int) * 937373016550000000000 ≤ (8251833638238215399179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8251833638238215399179 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G026082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G026082P04AtanPositive.lo = N3.frac (614101563074607145457733847081156346146492800991632474644821210800704113205752535207710851877805634222928232152819084858134852769043169523559012976599539462247285657420968651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eecba4899f142eed
  have hBridge10 : q11EdgeS002G026082P04AtanPositive.hi = N3.frac (614101563075024293654184866728190031063768569802980254419459840445504982786827360948359118951891462014607014914215898710211027497940682787898340074925427396381669520491138357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f65a862f4a1c1cd
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1602742120512 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (614101563074607145457733847081156346146492800991632474644821210800704113205752535207710851877805634222928232152819084858134852769043169523559012976599539462247285657420968651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 101293396196100535197003805492865259448305207887699272877024505044986555188565444092669559962000452017756810492851398583297638794361985798465413448738857828587535535676850176 rfl
  have hInt13 : (614101563074607145457733847081156346146492800991632474644821210800704113205752535207710851877805634222928232152819084858134852769043169523559012976599539462247285657420968651 : Int) * 1099511627776 < ((1602742120512 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 319991975040132923473693708488846751441976623438043165529475094028985864408716171120807300920343413007562305754365582555588622123093464287497968052013833371412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G026082P04AtanPositive.lo) = N3.frac (1602742120512) 1099511627776 := root129_rdn_cert (1602742120512 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1602742120514 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (614101563075024293654184866728190031063768569802980254419459840445504982786827360948359118951891462014607014914215898710211027497940682787898340074925427396381669520491138357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 138667317463550314891270164808533717804873377018446957395537714438878989347004768980886001440814448698136708201974170761911693029191446805305878928640441443696921888300204031 rfl
  have hInt17 : (614101563075024293654184866728190031063768569802980254419459840445504982786827360948359118951891462014607014914215898710211027497940682787898340074925427396381669520491138357 : Int) * 1099511627776 ≤ (1602742120514 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 282618053772683143779427349173178293085408454307295481010961884635093430250276846232590859441529416327182408045242810376974567888264003280657502572112249756303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G026082P04AtanPositive.hi) = N3.frac (1602742120514) 1099511627776 := root129_rup_cert (1602742120514 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G026082P04AtanValue.lo = N3.frac (25042845633) (17179869184) := rfl
  have hBridge20 : q11EdgeS002G026082P04AtanValue.hi = N3.frac (801371060257) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1602742120512 : Int) * 17179869184 = (25042845633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G026082P04AtanPositive.lo) = q11EdgeS002G026082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1602742120514 : Int) * 549755813888 = (801371060257 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G026082P04AtanPositive.hi) = q11EdgeS002G026082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G026082P04 : EV := ⟨⟨((-75184031423 : Rat) / 137438953472), ((-75184031225 : Rat) / 137438953472)⟩, ⟨((1101113518703 : Rat) / 2199023255552), ((550556760317 : Rat) / 1099511627776)⟩, ⟨((25042845633 : Rat) / 17179869184), ((801371060257 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G026082P04AtU_exact : edge q11EdgeS002G026082P04U q11EdgeS002G026082Y = q11EdgeS002G026082P04 := by
  refine q11Edge082_exact q11EdgeS002G026082P04U q11EdgeS002G026082Y q11EdgeS002G026082P04LogArgument q11EdgeS002G026082P04AtanArgument q11EdgeS002G026082P04LogValue q11EdgeS002G026082P04AtanValue q11EdgeS002G026082P04
    q11EdgeS002G026082P04LogArgument_exact q11EdgeS002G026082P04AtanArgument_exact q11EdgeS002G026082P04LogValue_exact q11EdgeS002G026082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G026082P04U = N3.frac (8251833638238215399179) (5033510732905781605000) := rfl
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
  have hInt18 : (0 : Int) * 5033510732905781605000 ≤ (8251833638238215399179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8251833638238215399179 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G026082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006702146581156321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006702146581156320 rfl
  have hInt22 : (0 : Int) * 1006702146581156321 ≤ (187474603310000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187474603310000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G026082P04LogValue.lo = N3.frac (1101113518703) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G026082P04LogValue.hi = N3.frac (550556760317) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1101113518703 : Int) * (2199023255552 : Int) = (1101113518703 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.lo) = N3.frac (1101113518703) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (550556760317 : Int) * (1099511627776 : Int) = (550556760317 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.hi) = N3.frac (550556760317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G026082P04AtanValue.lo = N3.frac (25042845633) (17179869184) := rfl
  have hBridge37 : q11EdgeS002G026082P04AtanValue.hi = N3.frac (801371060257) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1101113518703 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1097909736849 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1097909736849) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (651106303454729729288836218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8251833638238215399179 : Int) * (-1097909736849 : Int) * (651106303454729729288836218880000 : Int) = (-532927558722343843111058551802763 : Int) * 5033510732905781605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.lo) - (1 : Rat))) = N3.frac (-532927558722343843111058551802763) (651106303454729729288836218880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (135117274886845769017458688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (187474603310000000 : Int) * (25042845633 : Int) * (135117274886845769017458688 : Int) = (36678887115626881603359375 : Int) * 1006702146581156321 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS002G026082Y * q11EdgeS002G026082P04AtanValue.lo) = N3.frac (36678887115626881603359375) (135117274886845769017458688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (651106303454729729288836218880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (135117274886845769017458688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11068807158730405397910215720960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-532927558722343843111058551802763 : Int) * 135117274886845769017458688 + (36678887115626881603359375 : Int) * 651106303454729729288836218880000) * (11068807158730405397910215720960000 : Int) = (-6055034065767691191940795380646971 : Int) * 651106303454729729288836218880000 * 135117274886845769017458688 := rfl
  have hBridge57 : ((q11EdgeS002G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P04AtanValue.lo)) = N3.frac (-6055034065767691191940795380646971) (11068807158730405397910215720960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((550556760317 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-548954867459 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.hi) - (1 : Rat)) = N3.frac (-548954867459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5033510732905781605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8251833638238215399179 : Int) * (-548954867459 : Int) * (5534403579365202698955107860480000 : Int) = (-4529884241172777288725000722416161 : Int) * 5033510732905781605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.hi) - (1 : Rat))) = N3.frac (-4529884241172777288725000722416161) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006702146581156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (187474603310000000 : Int) * (801371060257 : Int) * (4323752796379064608558678016 : Int) = (1173724387701524856645859375 : Int) * 1006702146581156321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G026082Y * q11EdgeS002G026082P04AtanValue.hi) = N3.frac (1173724387701524856645859375) (4323752796379064608558678016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4323752796379064608558678016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5534403579365202698955107860480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4529884241172777288725000722416161 : Int) * 4323752796379064608558678016 + (1173724387701524856645859375 : Int) * 5534403579365202698955107860480000) * (5534403579365202698955107860480000 : Int) = (-3027517024914825472218300722416161 : Int) * 5534403579365202698955107860480000 * 4323752796379064608558678016 := rfl
  have hBridge77 : ((q11EdgeS002G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P04AtanValue.hi)) = N3.frac (-3027517024914825472218300722416161) (5534403579365202698955107860480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11068807158730405397910215720960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-601472251384 : Int) * 11068807158730405397910215720960000 ≤ (-6055034065767691191940795380646971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5547604255962236783629305594773504 rfl
  have hInt80 : (-6055034065767691191940795380646971 : Int) * 1099511627776 < ((-601472251384 : Int)+1) * 11068807158730405397910215720960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5521202902768168614280910126186495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P04AtanValue.lo))) = N3.frac (-601472251384) 1099511627776 := root129_rdn_cert (-601472251384 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5534403579365202698955107860480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-601472249800 : Int)-1) * 5534403579365202698955107860480000 < (-3027517024914825472218300722416161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3843224039234343823055302965592063 rfl
  have hInt84 : (-3027517024914825472218300722416161 : Int) * 1099511627776 ≤ (-601472249800 : Int) * 5534403579365202698955107860480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1691179540130858875899804894887936 rfl
  have hBridge85 : (rup ((q11EdgeS002G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P04AtanValue.hi))) = N3.frac (-601472249800) 1099511627776 := root129_rup_cert (-601472249800 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G026082P04.g.lo = N3.frac (-75184031423) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-601472251384 : Int) * 137438953472 = (-75184031423 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P04AtanValue.lo))) = q11EdgeS002G026082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G026082P04.g.hi = N3.frac (-75184031225) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-601472249800 : Int) * 137438953472 = (-75184031225 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G026082Y * q11EdgeS002G026082P04AtanValue.hi))) = q11EdgeS002G026082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G026082P04.l.lo = N3.frac (1101113518703) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1101113518703 : Int) * 2199023255552 = (1101113518703 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.lo) = q11EdgeS002G026082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G026082P04.l.hi = N3.frac (550556760317) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (550556760317 : Int) * 1099511627776 = (550556760317 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G026082P04LogValue.hi) = q11EdgeS002G026082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G026082P04.a.lo = N3.frac (25042845633) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (25042845633 : Int) * 17179869184 = (25042845633 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS002G026082P04AtanValue.lo = q11EdgeS002G026082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G026082P04.a.hi = N3.frac (801371060257) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (801371060257 : Int) * 549755813888 = (801371060257 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G026082P04AtanValue.hi = q11EdgeS002G026082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G026082P04_exact : edge (q11EdgeS002G026082X - pinnedEdge 4) q11EdgeS002G026082Y = q11EdgeS002G026082P04 := by
  rw [q11EdgeS002G026082P04U_exact]
  exact q11EdgeS002G026082P04AtU_exact

end Li2Lean.P0.Q11Data
end
