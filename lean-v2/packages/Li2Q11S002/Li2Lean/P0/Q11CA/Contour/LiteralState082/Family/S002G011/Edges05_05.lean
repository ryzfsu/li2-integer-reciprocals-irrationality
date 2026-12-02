/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G011.Coordinates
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
def q11EdgeS002G011082P05U : Rat := ((59622425031150869093 : Rat) / 39255523282139222500)
def q11EdgeS002G011082P05LogArgument : Rat := ((3594373933543107928657063320249222642649 : Rat) / 1540996108154574555704275872904506250000)
def q11EdgeS002G011082P05AtanArgument : Rat := ((59622425031150869093 : Rat) / 6288113146875000000)
theorem q11EdgeS002G011082P05U_exact : q11EdgeS002G011082X - pinnedEdge 5 = q11EdgeS002G011082P05U := by
  have hBridge1 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78511046564278445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187942015806045377561 : Int) * 32 - (28 : Int) * 78511046564278445000) * (39255523282139222500 : Int) = (59622425031150869093 : Int) * 78511046564278445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G011082X - pinnedEdge 5) = N3.frac (59622425031150869093) (39255523282139222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082P05U = N3.frac (59622425031150869093) (39255523282139222500) := rfl
  have hInt9 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (59622425031150869093 : Int) * 39255523282139222500 = (59622425031150869093 : Int) * 39255523282139222500 := rfl
  have hBridge12 : (q11EdgeS002G011082X - pinnedEdge 5) = q11EdgeS002G011082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G011082P05LogArgument_exact : q11EdgeS002G011082P05U ^ 2 + q11EdgeS002G011082Y ^ 2 = q11EdgeS002G011082P05LogArgument := by
  have hBridge1 : q11EdgeS002G011082P05U = N3.frac (59622425031150869093) (39255523282139222500) := rfl
  have hInt2 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59622425031150869093 : Int) * (59622425031150869093 : Int) * (1540996108154574555704275872904506250000 : Int) = (3554833566595205713334797695249222642649 : Int) * 39255523282139222500 * 39255523282139222500 := rfl
  have hBridge6 : (q11EdgeS002G011082P05U * q11EdgeS002G011082P05U) = N3.frac (3554833566595205713334797695249222642649) (1540996108154574555704275872904506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05U ^ 2) = (q11EdgeS002G011082P05U * q11EdgeS002G011082P05U) := pow_two q11EdgeS002G011082P05U
  have hBridge8 : (q11EdgeS002G011082P05U ^ 2) = N3.frac (3554833566595205713334797695249222642649) (1540996108154574555704275872904506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt10 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2515245258750000 : Int) * (2515245258750000 : Int) * (246559377304731928912684139664721 : Int) = (6326458711664354451562500000000 : Int) * 15702209312855689 * 15702209312855689 := rfl
  have hBridge14 : (q11EdgeS002G011082Y * q11EdgeS002G011082Y) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G011082Y ^ 2) = (q11EdgeS002G011082Y * q11EdgeS002G011082Y) := pow_two q11EdgeS002G011082Y
  have hBridge16 : (q11EdgeS002G011082Y ^ 2) = N3.frac (6326458711664354451562500000000) (246559377304731928912684139664721) := hBridge15.trans hBridge14
  have hInt17 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246559377304731928912684139664721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3554833566595205713334797695249222642649 : Int) * 246559377304731928912684139664721 + (6326458711664354451562500000000 : Int) * 1540996108154574555704275872904506250000) * (1540996108154574555704275872904506250000 : Int) = (3594373933543107928657063320249222642649 : Int) * 1540996108154574555704275872904506250000 * 246559377304731928912684139664721 := rfl
  have hBridge21 : ((q11EdgeS002G011082P05U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = N3.frac (3594373933543107928657063320249222642649) (1540996108154574555704275872904506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G011082P05LogArgument = N3.frac (3594373933543107928657063320249222642649) (1540996108154574555704275872904506250000) := rfl
  have hInt23 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3594373933543107928657063320249222642649 : Int) * 1540996108154574555704275872904506250000 = (3594373933543107928657063320249222642649 : Int) * 1540996108154574555704275872904506250000 := rfl
  have hBridge26 : ((q11EdgeS002G011082P05U ^ 2) + (q11EdgeS002G011082Y ^ 2)) = q11EdgeS002G011082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G011082P05AtanArgument_exact : q11EdgeS002G011082P05U / q11EdgeS002G011082Y = q11EdgeS002G011082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G011082P05U = N3.frac (59622425031150869093) (39255523282139222500) := rfl
  have hBridge2 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
  have hInt3 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6288113146875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2515245258750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59622425031150869093 : Int) * 15702209312855689 * (6288113146875000000 : Int) = (59622425031150869093 : Int) * 39255523282139222500 * (2515245258750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G011082P05U / q11EdgeS002G011082Y) = N3.frac (59622425031150869093) (6288113146875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G011082P05AtanArgument = N3.frac (59622425031150869093) (6288113146875000000) := rfl
  have hInt10 : (6288113146875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6288113146875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59622425031150869093 : Int) * 6288113146875000000 = (59622425031150869093 : Int) * 6288113146875000000 := rfl
  have hBridge13 : (q11EdgeS002G011082P05U / q11EdgeS002G011082Y) = q11EdgeS002G011082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G011082P05LogK : Int := 1
def q11EdgeS002G011082P05LogDown : Rat := ((320576404573 : Rat) / 274877906944)
def q11EdgeS002G011082P05LogUp : Rat := ((1282305618293 : Rat) / 1099511627776)
def q11EdgeS002G011082P05LogY : Rat := ((45698497629 : Rat) / 595454311517)
theorem q11EdgeS002G011082P05LogK_exact : logRed q11EdgeS002G011082P05LogArgument = q11EdgeS002G011082P05LogK := by
  have hBridge1 : q11EdgeS002G011082P05LogArgument = N3.frac (3594373933543107928657063320249222642649) (1540996108154574555704275872904506250000) := rfl
  have hInt2 : (1540996108154574555704275872904506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (649453546330943913586010663630143709849 : Int) * 3594373933543107928657063320249222642649 + (-1514850612292992633717803480809434165595 : Int) * 1540996108154574555704275872904506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G011082P05LogArgument.num = (3594373933543107928657063320249222642649 : Int) ∧ q11EdgeS002G011082P05LogArgument.den = (1540996108154574555704275872904506250000 : Nat) := N3.canonical hInt2 (649453546330943913586010663630143709849) (-1514850612292992633717803480809434165595) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3594373933543107928657063320249222642649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3594373933543107928657063320249222642649 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3594373933543107928657063320249222642649 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1540996108154574555704275872904506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1540996108154574555704275872904506250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1540996108154574555704275872904506250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3081992216309149111408551745809012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3594373933543107928657063320249222642649 : Int) * 1 * (3081992216309149111408551745809012500000 : Int) = (3594373933543107928657063320249222642649 : Int) * 1540996108154574555704275872904506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G011082P05LogArgument / pow2z (1 : Int)) = N3.frac (3594373933543107928657063320249222642649) (3081992216309149111408551745809012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3081992216309149111408551745809012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3081992216309149111408551745809012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3594373933543107928657063320249222642649 : Int) * 3 ≤ (4 : Int) * 3081992216309149111408551745809012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1544847064607272659663017022488382072053 rfl
  have hBridge42 : (q11EdgeS002G011082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3081992216309149111408551745809012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3081992216309149111408551745809012499999 rfl
  have hInt45 : (2 : Int) * 3081992216309149111408551745809012500000 ≤ (3594373933543107928657063320249222642649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4619137368011025563154086469129642927947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G011082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G011082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G011082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3594373933543107928657063320249222642649 : Int) - (Nat.log2 1540996108154574555704275872904506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G011082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G011082P05LogDown_exact : rdn (q11EdgeS002G011082P05LogArgument / pow2z q11EdgeS002G011082P05LogK) = q11EdgeS002G011082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G011082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P05LogArgument = N3.frac (3594373933543107928657063320249222642649) (1540996108154574555704275872904506250000) := rfl
  have hInt10 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3081992216309149111408551745809012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3594373933543107928657063320249222642649 : Int) * 1 * (3081992216309149111408551745809012500000 : Int) = (3594373933543107928657063320249222642649 : Int) * 1540996108154574555704275872904506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P05LogArgument / pow2z q11EdgeS002G011082P05LogK) = N3.frac (3594373933543107928657063320249222642649) (3081992216309149111408551745809012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3081992216309149111408551745809012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1282305618292 : Int) * 3081992216309149111408551745809012500000 ≤ (3594373933543107928657063320249222642649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171788182614031501224176259181700618624 rfl
  have hInt18 : (3594373933543107928657063320249222642649 : Int) * 1099511627776 < ((1282305618292 : Int)+1) * 3081992216309149111408551745809012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2910204033695117610184375486627311881375 rfl
  have hBridge19 : (rdn (q11EdgeS002G011082P05LogArgument / pow2z q11EdgeS002G011082P05LogK)) = N3.frac (1282305618292) 1099511627776 := root129_rdn_cert (1282305618292 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P05LogDown = N3.frac (320576404573) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1282305618292 : Int) * 274877906944 = (320576404573 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G011082P05LogArgument / pow2z q11EdgeS002G011082P05LogK)) = q11EdgeS002G011082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P05LogUp_exact : rup (q11EdgeS002G011082P05LogArgument / pow2z q11EdgeS002G011082P05LogK) = q11EdgeS002G011082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G011082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G011082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G011082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P05LogArgument = N3.frac (3594373933543107928657063320249222642649) (1540996108154574555704275872904506250000) := rfl
  have hInt10 : (1540996108154574555704275872904506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3081992216309149111408551745809012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3594373933543107928657063320249222642649 : Int) * 1 * (3081992216309149111408551745809012500000 : Int) = (3594373933543107928657063320249222642649 : Int) * 1540996108154574555704275872904506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P05LogArgument / pow2z q11EdgeS002G011082P05LogK) = N3.frac (3594373933543107928657063320249222642649) (3081992216309149111408551745809012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3081992216309149111408551745809012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1282305618293 : Int)-1) * 3081992216309149111408551745809012500000 < (3594373933543107928657063320249222642649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171788182614031501224176259181700618623 rfl
  have hInt18 : (3594373933543107928657063320249222642649 : Int) * 1099511627776 ≤ (1282305618293 : Int) * 3081992216309149111408551745809012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2910204033695117610184375486627311881376 rfl
  have hBridge19 : (rup (q11EdgeS002G011082P05LogArgument / pow2z q11EdgeS002G011082P05LogK)) = N3.frac (1282305618293) 1099511627776 := root129_rup_cert (1282305618293 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G011082P05LogUp = N3.frac (1282305618293) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1282305618293 : Int) * 1099511627776 = (1282305618293 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G011082P05LogArgument / pow2z q11EdgeS002G011082P05LogK)) = q11EdgeS002G011082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G011082P05LogY_exact : logCoordinate q11EdgeS002G011082P05LogDown = q11EdgeS002G011082P05LogY := by
  have hBridge1 : q11EdgeS002G011082P05LogDown = N3.frac (320576404573) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((320576404573 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (45698497629 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G011082P05LogDown - (1 : Rat)) = N3.frac (45698497629) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((320576404573 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (595454311517 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G011082P05LogDown + (1 : Rat)) = N3.frac (595454311517) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45698497629 : Int) * 274877906944 * (595454311517 : Int) = (45698497629 : Int) * 274877906944 * (595454311517 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G011082P05LogDown - (1 : Rat)) / (q11EdgeS002G011082P05LogDown + (1 : Rat))) = N3.frac (45698497629) (595454311517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G011082P05LogDown = ((q11EdgeS002G011082P05LogDown - (1 : Rat)) / (q11EdgeS002G011082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G011082P05LogDown = N3.frac (45698497629) (595454311517) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt23 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45698497629 : Int) * 595454311517 = (45698497629 : Int) * 595454311517 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G011082P05LogDown = q11EdgeS002G011082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G011082P05LogH0 : Rat := ((2161722805114485486451823530639640630761053160493062695368696885626316669868056287118921637054921085962657362444931690988 : Rat) / 2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865)
def q11EdgeS002G011082P05LogH1 : Rat := ((6106421923748321328286905665308241765427256261205114341929528907177195561489080685536870618700609 : Rat) / 18254483019519095367161133250951686064504972764853660691387283730112005558169550260113366113824355)
def q11EdgeS002G011082P05LogH2 : Rat := ((3446775812778314205318749350995656005753447222479280457142689592925736288 : Rat) / 17161347869465172712224434464319610724641604638637493043397535433118919065)
def q11EdgeS002G011082P05LogH3 : Rat := ((1389251823762236540399876938186591388645484350695 : Rat) / 9680203828787113383022434597979708640567940977117)
def q11EdgeS002G011082P05LogH4 : Rat := ((3919019382315958734848948 : Rat) / 35102017873314263405287611)
def q11EdgeS002G011082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P05LogP1 : Rat := ((2088352685547718621641 : Rat) / 354565837104184478841289)
def q11EdgeS002G011082P05LogP2 : Rat := ((4361216939234368533556958600662316913532881 : Rat) / 125716932841391082896395254519216995332051181521)
def q11EdgeS002G011082P05LogP3 : Rat := ((9107759107306295101968016281181832124416169241705235961051677721 : Rat) / 44574929531078370681102427180050936947121051009448033878954637488620569)
def q11EdgeS002G011082P05LogP4 : Rat := ((19020213191064793758089324150582105514239720871005822536740998605404921767116668160161 : Rat) / 15804747203046835815723924892598862393510798930609230035833146086677061089324285939492091873441)
def q11EdgeS002G011082P05LogP5 : Rat := ((39720913297250305006005055574006109381129910774674553558756464668287857720939325663488813865804774348644201 : Rat) / 5603823422268319641771485759186421513424163382201524085703506809364432861590621210843165060092768605828855128913305449)
def q11EdgeS002G011082P05LogP6 : Rat := ((82951275956720761457851204504805805999358567798847588190267429256685704158534363185765877980316741126610843017466120348847753841 : Rat) / 1986924342700602615135880471851315585153607738559286113291604891019884691840680250566819773503083017875670316548341283533952951006966449883761)
theorem q11EdgeS002G011082P05LogH6_exact : hsum (q11EdgeS002G011082P05LogY ^ 2) 6 0 = q11EdgeS002G011082P05LogH6 := by
  have hBridge1 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt2 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge6 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge8 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G011082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G011082P05LogH5_exact : hsum (q11EdgeS002G011082P05LogY ^ 2) 5 1 = q11EdgeS002G011082P05LogH5 := by
  have hBridge1 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt2 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge6 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge8 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2088352685547718621641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 354565837104184478841289 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH6)) = q11EdgeS002G011082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P05LogY ^ 2) 5 0 q11EdgeS002G011082P05LogH6 q11EdgeS002G011082P05LogH5 q11EdgeS002G011082P05LogH6_exact hBridge32
theorem q11EdgeS002G011082P05LogH4_exact : hsum (q11EdgeS002G011082P05LogY ^ 2) 4 2 = q11EdgeS002G011082P05LogH4 := by
  have hBridge1 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt2 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge6 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge8 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P05LogH4 = N3.frac (3919019382315958734848948) (35102017873314263405287611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3900224208146029267254179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2088352685547718621641 : Int) * (1 : Int) * (3900224208146029267254179 : Int) = (2088352685547718621641 : Int) * 354565837104184478841289 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH5) = N3.frac (2088352685547718621641) (3900224208146029267254179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3900224208146029267254179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35102017873314263405287611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3900224208146029267254179 + (2088352685547718621641 : Int) * 9) * (35102017873314263405287611 : Int) = (3919019382315958734848948 : Int) * 9 * 3900224208146029267254179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH5)) = N3.frac (3919019382315958734848948) (35102017873314263405287611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35102017873314263405287611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35102017873314263405287611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3919019382315958734848948 : Int) * 35102017873314263405287611 = (3919019382315958734848948 : Int) * 35102017873314263405287611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH5)) = q11EdgeS002G011082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P05LogY ^ 2) 4 1 q11EdgeS002G011082P05LogH5 q11EdgeS002G011082P05LogH4 q11EdgeS002G011082P05LogH5_exact hBridge32
theorem q11EdgeS002G011082P05LogH3_exact : hsum (q11EdgeS002G011082P05LogY ^ 2) 3 3 = q11EdgeS002G011082P05LogH3 := by
  have hBridge1 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt2 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge6 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge8 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P05LogH3 = N3.frac (1389251823762236540399876938186591388645484350695) (9680203828787113383022434597979708640567940977117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P05LogH4 = N3.frac (3919019382315958734848948) (35102017873314263405287611) := rfl
  have hInt19 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35102017873314263405287611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1382886261255301911860347799711386948652562996731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2088352685547718621641 : Int) * (3919019382315958734848948 : Int) * (1382886261255301911860347799711386948652562996731 : Int) = (909366072419232648504162639314919998988764852 : Int) * 354565837104184478841289 * 35102017873314263405287611 := rfl
  have hBridge23 : ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH4) = N3.frac (909366072419232648504162639314919998988764852) (1382886261255301911860347799711386948652562996731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1382886261255301911860347799711386948652562996731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9680203828787113383022434597979708640567940977117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1382886261255301911860347799711386948652562996731 + (909366072419232648504162639314919998988764852 : Int) * 7) * (9680203828787113383022434597979708640567940977117 : Int) = (1389251823762236540399876938186591388645484350695 : Int) * 7 * 1382886261255301911860347799711386948652562996731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH4)) = N3.frac (1389251823762236540399876938186591388645484350695) (9680203828787113383022434597979708640567940977117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9680203828787113383022434597979708640567940977117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9680203828787113383022434597979708640567940977117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1389251823762236540399876938186591388645484350695 : Int) * 9680203828787113383022434597979708640567940977117 = (1389251823762236540399876938186591388645484350695 : Int) * 9680203828787113383022434597979708640567940977117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH4)) = q11EdgeS002G011082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P05LogY ^ 2) 3 2 q11EdgeS002G011082P05LogH4 q11EdgeS002G011082P05LogH3 q11EdgeS002G011082P05LogH4_exact hBridge32
theorem q11EdgeS002G011082P05LogH2_exact : hsum (q11EdgeS002G011082P05LogY ^ 2) 2 4 = q11EdgeS002G011082P05LogH2 := by
  have hBridge1 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt2 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge6 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge8 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P05LogH2 = N3.frac (3446775812778314205318749350995656005753447222479280457142689592925736288) (17161347869465172712224434464319610724641604638637493043397535433118919065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P05LogH3 = N3.frac (1389251823762236540399876938186591388645484350695) (9680203828787113383022434597979708640567940977117) := rfl
  have hInt19 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9680203828787113383022434597979708640567940977117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3432269573893034542444886892863922144928320927727498608679507086623783813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2088352685547718621641 : Int) * (1389251823762236540399876938186591388645484350695 : Int) * (3432269573893034542444886892863922144928320927727498608679507086623783813 : Int) = (2901247777055932574772491626346772165025258950356369692636501260390495 : Int) * 354565837104184478841289 * 9680203828787113383022434597979708640567940977117 := rfl
  have hBridge23 : ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH3) = N3.frac (2901247777055932574772491626346772165025258950356369692636501260390495) (3432269573893034542444886892863922144928320927727498608679507086623783813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3432269573893034542444886892863922144928320927727498608679507086623783813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17161347869465172712224434464319610724641604638637493043397535433118919065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3432269573893034542444886892863922144928320927727498608679507086623783813 + (2901247777055932574772491626346772165025258950356369692636501260390495 : Int) * 5) * (17161347869465172712224434464319610724641604638637493043397535433118919065 : Int) = (3446775812778314205318749350995656005753447222479280457142689592925736288 : Int) * 5 * 3432269573893034542444886892863922144928320927727498608679507086623783813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH3)) = N3.frac (3446775812778314205318749350995656005753447222479280457142689592925736288) (17161347869465172712224434464319610724641604638637493043397535433118919065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17161347869465172712224434464319610724641604638637493043397535433118919065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17161347869465172712224434464319610724641604638637493043397535433118919065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3446775812778314205318749350995656005753447222479280457142689592925736288 : Int) * 17161347869465172712224434464319610724641604638637493043397535433118919065 = (3446775812778314205318749350995656005753447222479280457142689592925736288 : Int) * 17161347869465172712224434464319610724641604638637493043397535433118919065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH3)) = q11EdgeS002G011082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P05LogY ^ 2) 2 3 q11EdgeS002G011082P05LogH3 q11EdgeS002G011082P05LogH2 q11EdgeS002G011082P05LogH3_exact hBridge32
theorem q11EdgeS002G011082P05LogH1_exact : hsum (q11EdgeS002G011082P05LogY ^ 2) 1 5 = q11EdgeS002G011082P05LogH1 := by
  have hBridge1 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt2 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge6 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge8 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P05LogH1 = N3.frac (6106421923748321328286905665308241765427256261205114341929528907177195561489080685536870618700609) (18254483019519095367161133250951686064504972764853660691387283730112005558169550260113366113824355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P05LogH2 = N3.frac (3446775812778314205318749350995656005753447222479280457142689592925736288) (17161347869465172712224434464319610724641604638637493043397535433118919065) := rfl
  have hInt19 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17161347869465172712224434464319610724641604638637493043397535433118919065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6084827673173031789053711083650562021501657588284553563795761243370668519389850086704455371274785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2088352685547718621641 : Int) * (3446775812778314205318749350995656005753447222479280457142689592925736288 : Int) * (6084827673173031789053711083650562021501657588284553563795761243370668519389850086704455371274785 : Int) = (7198083525096513077731527219226581308532890973520259377922554602175680699743532944138415808608 : Int) * 354565837104184478841289 * 17161347869465172712224434464319610724641604638637493043397535433118919065 := rfl
  have hBridge23 : ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH2) = N3.frac (7198083525096513077731527219226581308532890973520259377922554602175680699743532944138415808608) (6084827673173031789053711083650562021501657588284553563795761243370668519389850086704455371274785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6084827673173031789053711083650562021501657588284553563795761243370668519389850086704455371274785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18254483019519095367161133250951686064504972764853660691387283730112005558169550260113366113824355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6084827673173031789053711083650562021501657588284553563795761243370668519389850086704455371274785 + (7198083525096513077731527219226581308532890973520259377922554602175680699743532944138415808608 : Int) * 3) * (18254483019519095367161133250951686064504972764853660691387283730112005558169550260113366113824355 : Int) = (6106421923748321328286905665308241765427256261205114341929528907177195561489080685536870618700609 : Int) * 3 * 6084827673173031789053711083650562021501657588284553563795761243370668519389850086704455371274785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH2)) = N3.frac (6106421923748321328286905665308241765427256261205114341929528907177195561489080685536870618700609) (18254483019519095367161133250951686064504972764853660691387283730112005558169550260113366113824355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18254483019519095367161133250951686064504972764853660691387283730112005558169550260113366113824355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18254483019519095367161133250951686064504972764853660691387283730112005558169550260113366113824355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6106421923748321328286905665308241765427256261205114341929528907177195561489080685536870618700609 : Int) * 18254483019519095367161133250951686064504972764853660691387283730112005558169550260113366113824355 = (6106421923748321328286905665308241765427256261205114341929528907177195561489080685536870618700609 : Int) * 18254483019519095367161133250951686064504972764853660691387283730112005558169550260113366113824355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH2)) = q11EdgeS002G011082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P05LogY ^ 2) 1 4 q11EdgeS002G011082P05LogH2 q11EdgeS002G011082P05LogH1 q11EdgeS002G011082P05LogH2_exact hBridge32
theorem q11EdgeS002G011082P05LogH0_exact : hsum (q11EdgeS002G011082P05LogY ^ 2) 0 6 = q11EdgeS002G011082P05LogH0 := by
  have hBridge1 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt2 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge6 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge8 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G011082P05LogH0 = N3.frac (2161722805114485486451823530639640630761053160493062695368696885626316669868056287118921637054921085962657362444931690988) (2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G011082P05LogH1 = N3.frac (6106421923748321328286905665308241765427256261205114341929528907177195561489080685536870618700609) (18254483019519095367161133250951686064504972764853660691387283730112005558169550260113366113824355) := rfl
  have hInt19 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18254483019519095367161133250951686064504972764853660691387283730112005558169550260113366113824355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2088352685547718621641 : Int) * (6106421923748321328286905665308241765427256261205114341929528907177195561489080685536870618700609 : Int) * (2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865 : Int) = (4250787541182424369801513352868348092750258345475922372846764021010018155667120944303088919205172718548137813309093123 : Int) * 354565837104184478841289 * 18254483019519095367161133250951686064504972764853660691387283730112005558169550260113366113824355 := rfl
  have hBridge23 : ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH1) = N3.frac (4250787541182424369801513352868348092750258345475922372846764021010018155667120944303088919205172718548137813309093123) (2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865 + (4250787541182424369801513352868348092750258345475922372846764021010018155667120944303088919205172718548137813309093123 : Int) * 1) * (2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865 : Int) = (2161722805114485486451823530639640630761053160493062695368696885626316669868056287118921637054921085962657362444931690988 : Int) * 1 * 2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH1)) = N3.frac (2161722805114485486451823530639640630761053160493062695368696885626316669868056287118921637054921085962657362444931690988) (2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2161722805114485486451823530639640630761053160493062695368696885626316669868056287118921637054921085962657362444931690988 : Int) * 2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865 = (2161722805114485486451823530639640630761053160493062695368696885626316669868056287118921637054921085962657362444931690988 : Int) * 2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G011082P05LogY ^ 2) * q11EdgeS002G011082P05LogH1)) = q11EdgeS002G011082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G011082P05LogY ^ 2) 0 5 q11EdgeS002G011082P05LogH1 q11EdgeS002G011082P05LogH0 q11EdgeS002G011082P05LogH1_exact hBridge32
theorem q11EdgeS002G011082P05LogP0_exact : (q11EdgeS002G011082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P05LogP0 := by
  have hBridge1 : q11EdgeS002G011082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G011082P05LogP1_exact : (q11EdgeS002G011082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P05LogP1 := by
  have hBridge1 : q11EdgeS002G011082P05LogP1 = N3.frac (2088352685547718621641) (354565837104184478841289) := rfl
  have hBridge2 : q11EdgeS002G011082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt4 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge8 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge10 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2088352685547718621641 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 1 * 354565837104184478841289 := rfl
  have hBridge15 : (q11EdgeS002G011082P05LogP0 * (q11EdgeS002G011082P05LogY ^ 2)) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2088352685547718621641 : Int) * 354565837104184478841289 = (2088352685547718621641 : Int) * 354565837104184478841289 := rfl
  have hBridge19 : (q11EdgeS002G011082P05LogP0 * (q11EdgeS002G011082P05LogY ^ 2)) = q11EdgeS002G011082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P05LogY ^ 2) 0 q11EdgeS002G011082P05LogP0 q11EdgeS002G011082P05LogP1 q11EdgeS002G011082P05LogP0_exact hBridge19
theorem q11EdgeS002G011082P05LogP2_exact : (q11EdgeS002G011082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P05LogP2 := by
  have hBridge1 : q11EdgeS002G011082P05LogP2 = N3.frac (4361216939234368533556958600662316913532881) (125716932841391082896395254519216995332051181521) := rfl
  have hBridge2 : q11EdgeS002G011082P05LogP1 = N3.frac (2088352685547718621641) (354565837104184478841289) := rfl
  have hBridge3 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt4 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge8 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge10 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge9.trans hBridge8
  have hInt11 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (125716932841391082896395254519216995332051181521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2088352685547718621641 : Int) * (2088352685547718621641 : Int) * (125716932841391082896395254519216995332051181521 : Int) = (4361216939234368533556958600662316913532881 : Int) * 354565837104184478841289 * 354565837104184478841289 := rfl
  have hBridge15 : (q11EdgeS002G011082P05LogP1 * (q11EdgeS002G011082P05LogY ^ 2)) = N3.frac (4361216939234368533556958600662316913532881) (125716932841391082896395254519216995332051181521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (125716932841391082896395254519216995332051181521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (125716932841391082896395254519216995332051181521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4361216939234368533556958600662316913532881 : Int) * 125716932841391082896395254519216995332051181521 = (4361216939234368533556958600662316913532881 : Int) * 125716932841391082896395254519216995332051181521 := rfl
  have hBridge19 : (q11EdgeS002G011082P05LogP1 * (q11EdgeS002G011082P05LogY ^ 2)) = q11EdgeS002G011082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P05LogY ^ 2) 1 q11EdgeS002G011082P05LogP1 q11EdgeS002G011082P05LogP2 q11EdgeS002G011082P05LogP1_exact hBridge19
theorem q11EdgeS002G011082P05LogP3_exact : (q11EdgeS002G011082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P05LogP3 := by
  have hBridge1 : q11EdgeS002G011082P05LogP3 = N3.frac (9107759107306295101968016281181832124416169241705235961051677721) (44574929531078370681102427180050936947121051009448033878954637488620569) := rfl
  have hBridge2 : q11EdgeS002G011082P05LogP2 = N3.frac (4361216939234368533556958600662316913532881) (125716932841391082896395254519216995332051181521) := rfl
  have hBridge3 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt4 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge8 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge10 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge9.trans hBridge8
  have hInt11 : (125716932841391082896395254519216995332051181521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44574929531078370681102427180050936947121051009448033878954637488620569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4361216939234368533556958600662316913532881 : Int) * (2088352685547718621641 : Int) * (44574929531078370681102427180050936947121051009448033878954637488620569 : Int) = (9107759107306295101968016281181832124416169241705235961051677721 : Int) * 125716932841391082896395254519216995332051181521 * 354565837104184478841289 := rfl
  have hBridge15 : (q11EdgeS002G011082P05LogP2 * (q11EdgeS002G011082P05LogY ^ 2)) = N3.frac (9107759107306295101968016281181832124416169241705235961051677721) (44574929531078370681102427180050936947121051009448033878954637488620569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44574929531078370681102427180050936947121051009448033878954637488620569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44574929531078370681102427180050936947121051009448033878954637488620569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9107759107306295101968016281181832124416169241705235961051677721 : Int) * 44574929531078370681102427180050936947121051009448033878954637488620569 = (9107759107306295101968016281181832124416169241705235961051677721 : Int) * 44574929531078370681102427180050936947121051009448033878954637488620569 := rfl
  have hBridge19 : (q11EdgeS002G011082P05LogP2 * (q11EdgeS002G011082P05LogY ^ 2)) = q11EdgeS002G011082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P05LogY ^ 2) 2 q11EdgeS002G011082P05LogP2 q11EdgeS002G011082P05LogP3 q11EdgeS002G011082P05LogP2_exact hBridge19
theorem q11EdgeS002G011082P05LogP4_exact : (q11EdgeS002G011082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P05LogP4 := by
  have hBridge1 : q11EdgeS002G011082P05LogP4 = N3.frac (19020213191064793758089324150582105514239720871005822536740998605404921767116668160161) (15804747203046835815723924892598862393510798930609230035833146086677061089324285939492091873441) := rfl
  have hBridge2 : q11EdgeS002G011082P05LogP3 = N3.frac (9107759107306295101968016281181832124416169241705235961051677721) (44574929531078370681102427180050936947121051009448033878954637488620569) := rfl
  have hBridge3 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt4 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge8 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge10 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge9.trans hBridge8
  have hInt11 : (44574929531078370681102427180050936947121051009448033878954637488620569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15804747203046835815723924892598862393510798930609230035833146086677061089324285939492091873441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9107759107306295101968016281181832124416169241705235961051677721 : Int) * (2088352685547718621641 : Int) * (15804747203046835815723924892598862393510798930609230035833146086677061089324285939492091873441 : Int) = (19020213191064793758089324150582105514239720871005822536740998605404921767116668160161 : Int) * 44574929531078370681102427180050936947121051009448033878954637488620569 * 354565837104184478841289 := rfl
  have hBridge15 : (q11EdgeS002G011082P05LogP3 * (q11EdgeS002G011082P05LogY ^ 2)) = N3.frac (19020213191064793758089324150582105514239720871005822536740998605404921767116668160161) (15804747203046835815723924892598862393510798930609230035833146086677061089324285939492091873441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15804747203046835815723924892598862393510798930609230035833146086677061089324285939492091873441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15804747203046835815723924892598862393510798930609230035833146086677061089324285939492091873441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19020213191064793758089324150582105514239720871005822536740998605404921767116668160161 : Int) * 15804747203046835815723924892598862393510798930609230035833146086677061089324285939492091873441 = (19020213191064793758089324150582105514239720871005822536740998605404921767116668160161 : Int) * 15804747203046835815723924892598862393510798930609230035833146086677061089324285939492091873441 := rfl
  have hBridge19 : (q11EdgeS002G011082P05LogP3 * (q11EdgeS002G011082P05LogY ^ 2)) = q11EdgeS002G011082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P05LogY ^ 2) 3 q11EdgeS002G011082P05LogP3 q11EdgeS002G011082P05LogP4 q11EdgeS002G011082P05LogP3_exact hBridge19
theorem q11EdgeS002G011082P05LogP5_exact : (q11EdgeS002G011082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P05LogP5 := by
  have hBridge1 : q11EdgeS002G011082P05LogP5 = N3.frac (39720913297250305006005055574006109381129910774674553558756464668287857720939325663488813865804774348644201) (5603823422268319641771485759186421513424163382201524085703506809364432861590621210843165060092768605828855128913305449) := rfl
  have hBridge2 : q11EdgeS002G011082P05LogP4 = N3.frac (19020213191064793758089324150582105514239720871005822536740998605404921767116668160161) (15804747203046835815723924892598862393510798930609230035833146086677061089324285939492091873441) := rfl
  have hBridge3 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt4 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge8 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge10 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge9.trans hBridge8
  have hInt11 : (15804747203046835815723924892598862393510798930609230035833146086677061089324285939492091873441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5603823422268319641771485759186421513424163382201524085703506809364432861590621210843165060092768605828855128913305449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19020213191064793758089324150582105514239720871005822536740998605404921767116668160161 : Int) * (2088352685547718621641 : Int) * (5603823422268319641771485759186421513424163382201524085703506809364432861590621210843165060092768605828855128913305449 : Int) = (39720913297250305006005055574006109381129910774674553558756464668287857720939325663488813865804774348644201 : Int) * 15804747203046835815723924892598862393510798930609230035833146086677061089324285939492091873441 * 354565837104184478841289 := rfl
  have hBridge15 : (q11EdgeS002G011082P05LogP4 * (q11EdgeS002G011082P05LogY ^ 2)) = N3.frac (39720913297250305006005055574006109381129910774674553558756464668287857720939325663488813865804774348644201) (5603823422268319641771485759186421513424163382201524085703506809364432861590621210843165060092768605828855128913305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5603823422268319641771485759186421513424163382201524085703506809364432861590621210843165060092768605828855128913305449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5603823422268319641771485759186421513424163382201524085703506809364432861590621210843165060092768605828855128913305449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39720913297250305006005055574006109381129910774674553558756464668287857720939325663488813865804774348644201 : Int) * 5603823422268319641771485759186421513424163382201524085703506809364432861590621210843165060092768605828855128913305449 = (39720913297250305006005055574006109381129910774674553558756464668287857720939325663488813865804774348644201 : Int) * 5603823422268319641771485759186421513424163382201524085703506809364432861590621210843165060092768605828855128913305449 := rfl
  have hBridge19 : (q11EdgeS002G011082P05LogP4 * (q11EdgeS002G011082P05LogY ^ 2)) = q11EdgeS002G011082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P05LogY ^ 2) 4 q11EdgeS002G011082P05LogP4 q11EdgeS002G011082P05LogP5 q11EdgeS002G011082P05LogP4_exact hBridge19
theorem q11EdgeS002G011082P05LogP6_exact : (q11EdgeS002G011082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P05LogP6 := by
  have hBridge1 : q11EdgeS002G011082P05LogP6 = N3.frac (82951275956720761457851204504805805999358567798847588190267429256685704158534363185765877980316741126610843017466120348847753841) (1986924342700602615135880471851315585153607738559286113291604891019884691840680250566819773503083017875670316548341283533952951006966449883761) := rfl
  have hBridge2 : q11EdgeS002G011082P05LogP5 = N3.frac (39720913297250305006005055574006109381129910774674553558756464668287857720939325663488813865804774348644201) (5603823422268319641771485759186421513424163382201524085703506809364432861590621210843165060092768605828855128913305449) := rfl
  have hBridge3 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hInt4 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge8 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge10 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge9.trans hBridge8
  have hInt11 : (5603823422268319641771485759186421513424163382201524085703506809364432861590621210843165060092768605828855128913305449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1986924342700602615135880471851315585153607738559286113291604891019884691840680250566819773503083017875670316548341283533952951006966449883761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39720913297250305006005055574006109381129910774674553558756464668287857720939325663488813865804774348644201 : Int) * (2088352685547718621641 : Int) * (1986924342700602615135880471851315585153607738559286113291604891019884691840680250566819773503083017875670316548341283533952951006966449883761 : Int) = (82951275956720761457851204504805805999358567798847588190267429256685704158534363185765877980316741126610843017466120348847753841 : Int) * 5603823422268319641771485759186421513424163382201524085703506809364432861590621210843165060092768605828855128913305449 * 354565837104184478841289 := rfl
  have hBridge15 : (q11EdgeS002G011082P05LogP5 * (q11EdgeS002G011082P05LogY ^ 2)) = N3.frac (82951275956720761457851204504805805999358567798847588190267429256685704158534363185765877980316741126610843017466120348847753841) (1986924342700602615135880471851315585153607738559286113291604891019884691840680250566819773503083017875670316548341283533952951006966449883761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1986924342700602615135880471851315585153607738559286113291604891019884691840680250566819773503083017875670316548341283533952951006966449883761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1986924342700602615135880471851315585153607738559286113291604891019884691840680250566819773503083017875670316548341283533952951006966449883761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82951275956720761457851204504805805999358567798847588190267429256685704158534363185765877980316741126610843017466120348847753841 : Int) * 1986924342700602615135880471851315585153607738559286113291604891019884691840680250566819773503083017875670316548341283533952951006966449883761 = (82951275956720761457851204504805805999358567798847588190267429256685704158534363185765877980316741126610843017466120348847753841 : Int) * 1986924342700602615135880471851315585153607738559286113291604891019884691840680250566819773503083017875670316548341283533952951006966449883761 := rfl
  have hBridge19 : (q11EdgeS002G011082P05LogP5 * (q11EdgeS002G011082P05LogY ^ 2)) = q11EdgeS002G011082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P05LogY ^ 2) 5 q11EdgeS002G011082P05LogP5 q11EdgeS002G011082P05LogP6 q11EdgeS002G011082P05LogP5_exact hBridge19
def q11EdgeS002G011082P05LogPositive : QI := ⟨((931221253219 : Rat) / 1099511627776), ((931221253221 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082P05LogPositive_exact : logPos q11EdgeS002G011082P05LogArgument q11EdgeS002G011082P05LogK = q11EdgeS002G011082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G011082P05LogArgument q11EdgeS002G011082P05LogK q11EdgeS002G011082P05LogDown q11EdgeS002G011082P05LogUp q11EdgeS002G011082P05LogY q11EdgeS002G011082P05LogH0 q11EdgeS002G011082P05LogP6 q11EdgeS002G011082P05LogPositive
    q11EdgeS002G011082P05LogDown_exact q11EdgeS002G011082P05LogUp_exact q11EdgeS002G011082P05LogY_exact q11EdgeS002G011082P05LogH0_exact q11EdgeS002G011082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P05LogDown = N3.frac (320576404573) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G011082P05LogUp = N3.frac (1282305618293) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G011082P05LogY = N3.frac (45698497629) (595454311517) := rfl
  have hBridge7 : q11EdgeS002G011082P05LogH0 = N3.frac (2161722805114485486451823530639640630761053160493062695368696885626316669868056287118921637054921085962657362444931690988) (2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865) := rfl
  have hBridge8 : q11EdgeS002G011082P05LogP6 = N3.frac (82951275956720761457851204504805805999358567798847588190267429256685704158534363185765877980316741126610843017466120348847753841) (1986924342700602615135880471851315585153607738559286113291604891019884691840680250566819773503083017875670316548341283533952951006966449883761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (320576404573 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320576404572 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G011082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (595454311517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595454311516 rfl
  have hInt15 : (0 : Int) * 595454311517 ≤ (45698497629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45698497629 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G011082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45698497629 : Int) * (2161722805114485486451823530639640630761053160493062695368696885626316669868056287118921637054921085962657362444931690988 : Int) * (1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205 : Int) = (98787484484079544076173569237662026218246052320335182055254743908613916517968545979742583671991109789646602660229104523682078667452 : Int) * 595454311517 * 2157472017573303062082022017286772282668302902147586772995850121605306651712389166174618548135715913244109224631622597865 := rfl
  have hBridge21 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogH0) = N3.frac (98787484484079544076173569237662026218246052320335182055254743908613916517968545979742583671991109789646602660229104523682078667452) (1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (98787484484079544076173569237662026218246052320335182055254743908613916517968545979742583671991109789646602660229104523682078667452 : Int) * (1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205 : Int) = (197574968968159088152347138475324052436492104640670364110509487817227833035937091959485167343982219579293205320458209047364157334904 : Int) * 1 * 1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogH0)) = N3.frac (197574968968159088152347138475324052436492104640670364110509487817227833035937091959485167343982219579293205320458209047364157334904) (1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1986924342700602615135880471851315585153607738559286113291604891019884691840680250566819773503083017875670316548341283533952951006966449883761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1183122666519155094656745429769830220148333482652503046077071453038235255136719966054204717235500177686051872245166010835058043135323639286252590933575437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45698497629 : Int) * (82951275956720761457851204504805805999358567798847588190267429256685704158534363185765877980316741126610843017466120348847753841 : Int) * (1183122666519155094656745429769830220148333482652503046077071453038235255136719966054204717235500177686051872245166010835058043135323639286252590933575437 : Int) = (3790748687630728424096687852497662244567121486076472257845304516762576883886978036159746861432607903043432398439366706349647731784914142989 : Int) * 595454311517 * 1986924342700602615135880471851315585153607738559286113291604891019884691840680250566819773503083017875670316548341283533952951006966449883761 := rfl
  have hBridge31 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogP6) = N3.frac (3790748687630728424096687852497662244567121486076472257845304516762576883886978036159746861432607903043432398439366706349647731784914142989) (1183122666519155094656745429769830220148333482652503046077071453038235255136719966054204717235500177686051872245166010835058043135323639286252590933575437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (595454311517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45698497629 : Int) * (45698497629 : Int) * (354565837104184478841289 : Int) = (2088352685547718621641 : Int) * 595454311517 * 595454311517 := rfl
  have hBridge36 : (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) = N3.frac (2088352685547718621641) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G011082P05LogY ^ 2) = (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogY) := pow_two q11EdgeS002G011082P05LogY
  have hBridge38 : (q11EdgeS002G011082P05LogY ^ 2) = N3.frac (2088352685547718621641) (354565837104184478841289) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 354565837104184478841289 - (2088352685547718621641 : Int) * 1) * (354565837104184478841289 : Int) = (352477484418636760219648 : Int) * 1 * 354565837104184478841289 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G011082P05LogY ^ 2)) = N3.frac (352477484418636760219648) (354565837104184478841289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1183122666519155094656745429769830220148333482652503046077071453038235255136719966054204717235500177686051872245166010835058043135323639286252590933575437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (354565837104184478841289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1176154207803174371950106182736484658287478034671729871400806342864862983380056837357097028085670764458394973296869088680129243198626303406528264545501184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (352477484418636760219648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3790748687630728424096687852497662244567121486076472257845304516762576883886978036159746861432607903043432398439366706349647731784914142989 : Int) * 354565837104184478841289 * (1176154207803174371950106182736484658287478034671729871400806342864862983380056837357097028085670764458394973296869088680129243198626303406528264545501184 : Int) = (3790748687630728424096687852497662244567121486076472257845304516762576883886978036159746861432607903043432398439366706349647731784914142989 : Int) * 1183122666519155094656745429769830220148333482652503046077071453038235255136719966054204717235500177686051872245166010835058043135323639286252590933575437 * (352477484418636760219648 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogP6) / ((1 : Rat) - (q11EdgeS002G011082P05LogY ^ 2))) = N3.frac (3790748687630728424096687852497662244567121486076472257845304516762576883886978036159746861432607903043432398439366706349647731784914142989) (1176154207803174371950106182736484658287478034671729871400806342864862983380056837357097028085670764458394973296869088680129243198626303406528264545501184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1176154207803174371950106182736484658287478034671729871400806342864862983380056837357097028085670764458394973296869088680129243198626303406528264545501184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (588077103901587185975053091368242329143739017335864935700403171432431491690028418678548514042835382229197486648434544340064621599313151703264132272750592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3790748687630728424096687852497662244567121486076472257845304516762576883886978036159746861432607903043432398439366706349647731784914142989 : Int) * (588077103901587185975053091368242329143739017335864935700403171432431491690028418678548514042835382229197486648434544340064621599313151703264132272750592 : Int) = (3790748687630728424096687852497662244567121486076472257845304516762576883886978036159746861432607903043432398439366706349647731784914142989 : Int) * 1 * 1176154207803174371950106182736484658287478034671729871400806342864862983380056837357097028085670764458394973296869088680129243198626303406528264545501184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogP6) / ((1 : Rat) - (q11EdgeS002G011082P05LogY ^ 2)))) = N3.frac (3790748687630728424096687852497662244567121486076472257845304516762576883886978036159746861432607903043432398439366706349647731784914142989) (588077103901587185975053091368242329143739017335864935700403171432431491690028418678548514042835382229197486648434544340064621599313151703264132272750592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G011082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G011082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G011082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G011082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1282305618293 : Int) * 274877906944 - (320576404573 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS002G011082P05LogUp - q11EdgeS002G011082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1282305618292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (320576404573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1282305618292 : Int) = (1 : Int) * 1099511627776 * (320576404573 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G011082P05LogUp - q11EdgeS002G011082P05LogDown) / q11EdgeS002G011082P05LogDown) = N3.frac (1) (1282305618292) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (588077103901587185975053091368242329143739017335864935700403171432431491690028418678548514042835382229197486648434544340064621599313151703264132272750592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((197574968968159088152347138475324052436492104640670364110509487817227833035937091959485167343982219579293205320458209047364157334904 : Int) * 588077103901587185975053091368242329143739017335864935700403171432431491690028418678548514042835382229197486648434544340064621599313151703264132272750592 - (3790748687630728424096687852497662244567121486076472257845304516762576883886978036159746861432607903043432398439366706349647731784914142989 : Int) * 1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205) * (226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920 : Int) = (34820364022992008768255831508033231739460064581795517626706913299832257812005100378009747780028202196310512170310028470369068505021220070216206758723446131 : Int) * 1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205 * 588077103901587185975053091368242329143739017335864935700403171432431491690028418678548514042835382229197486648434544340064621599313151703264132272750592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogP6) / ((1 : Rat) - (q11EdgeS002G011082P05LogY ^ 2))))) = N3.frac (34820364022992008768255831508033231739460064581795517626706913299832257812005100378009747780028202196310512170310028470369068505021220070216206758723446131) (226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G011082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (21592110157214266452827018754651384040864898841315078758683702564381229810777753943561666288994943824600318180050592381565559321950489368987721531392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((34820364022992008768255831508033231739460064581795517626706913299832257812005100378009747780028202196310512170310028470369068505021220070216206758723446131 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920) * (21592110157214266452827018754651384040864898841315078758683702564381229810777753943561666288994943824600318180050592381565559321950489368987721531392000000000000000000000 : Int) = (18287238963477194762480230640142504015427197406923737643141094294132339487485825385020267906067576954082755391407282654157550370959632716745432484408594443316693657390339 : Int) * 226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogP6) / ((1 : Rat) - (q11EdgeS002G011082P05LogY ^ 2))))) + ((q11EdgeS002G011082P05LogK : Rat) * L2.lo)) = N3.frac (18287238963477194762480230640142504015427197406923737643141094294132339487485825385020267906067576954082755391407282654157550370959632716745432484408594443316693657390339) (21592110157214266452827018754651384040864898841315078758683702564381229810777753943561666288994943824600318180050592381565559321950489368987721531392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (588077103901587185975053091368242329143739017335864935700403171432431491690028418678548514042835382229197486648434544340064621599313151703264132272750592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((197574968968159088152347138475324052436492104640670364110509487817227833035937091959485167343982219579293205320458209047364157334904 : Int) * 588077103901587185975053091368242329143739017335864935700403171432431491690028418678548514042835382229197486648434544340064621599313151703264132272750592 + (3790748687630728424096687852497662244567121486076472257845304516762576883886978036159746861432607903043432398439366706349647731784914142989 : Int) * 1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205) * (226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920 : Int) = (34820364022994927644745307168919786189106487781723834310251192183470798696483007562210340753116045201393815278395371913315866817385109298969681142613547661 : Int) * 1284676014841304099911638328886730461927412816277104302637259701658608599109061200043677192180250842998671960308971531958282529111205 * 588077103901587185975053091368242329143739017335864935700403171432431491690028418678548514042835382229197486648434544340064621599313151703264132272750592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogP6) / ((1 : Rat) - (q11EdgeS002G011082P05LogY ^ 2))))) = N3.frac (34820364022994927644745307168919786189106487781723834310251192183470798696483007562210340753116045201393815278395371913315866817385109298969681142613547661) (226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1282305618292 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((34820364022994927644745307168919786189106487781723834310251192183470798696483007562210340753116045201393815278395371913315866817385109298969681142613547661 : Int) * 1282305618292 + (1 : Int) * 226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920) * (226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920 : Int) = (34820364023171492171775675544571344688701642963238881067748837605979852039512845670691550116042448635377664376243555165826562586510096252533226532122401421 : Int) * 226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920 * 1282305618292 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogP6) / ((1 : Rat) - (q11EdgeS002G011082P05LogY ^ 2))))) + ((q11EdgeS002G011082P05LogUp - q11EdgeS002G011082P05LogDown) / q11EdgeS002G011082P05LogDown)) = N3.frac (34820364023171492171775675544571344688701642963238881067748837605979852039512845670691550116042448635377664376243555165826562586510096252533226532122401421) (226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G011082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (21592110157214266452827018754651384040864898841315078758683702564381229810777753943561666288994943824600318180050592381565559321950489368987721531392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((34820364023171492171775675544571344688701642963238881067748837605979852039512845670691550116042448635377664376243555165826562586510096252533226532122401421 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920) * (21592110157214266452827018754651384040864898841315078758683702564381229810777753943561666288994943824600318180050592381565559321950489368987721531392000000000000000000000 : Int) = (18287238963494311633717628188964928333344255762409666821165602181764890893178154840747205053238111791830176025089535377624016808666439231665471151392646229110547101577981 : Int) * 226409685002111066600395440176773296720339521674308000244655221001486124300660941191241177906491622158241032359647299570924879315735563405756690925008977920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogP6) / ((1 : Rat) - (q11EdgeS002G011082P05LogY ^ 2))))) + ((q11EdgeS002G011082P05LogUp - q11EdgeS002G011082P05LogDown) / q11EdgeS002G011082P05LogDown)) + ((q11EdgeS002G011082P05LogK : Rat) * L2.hi)) = N3.frac (18287238963494311633717628188964928333344255762409666821165602181764890893178154840747205053238111791830176025089535377624016808666439231665471151392646229110547101577981) (21592110157214266452827018754651384040864898841315078758683702564381229810777753943561666288994943824600318180050592381565559321950489368987721531392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (21592110157214266452827018754651384040864898841315078758683702564381229810777753943561666288994943824600318180050592381565559321950489368987721531392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (931221253219 : Int) * 21592110157214266452827018754651384040864898841315078758683702564381229810777753943561666288994943824600318180050592381565559321950489368987721531392000000000000000000000 ≤ (18287238963477194762480230640142504015427197406923737643141094294132339487485825385020267906067576954082755391407282654157550370959632716745432484408594443316693657390339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17733106241453932032916546619906629231316373000906008145221459775679190401022414106235987540861172004599432068883877339115801916793046058953327504518407511586486106456064 rfl
  have hInt114 : (18287238963477194762480230640142504015427197406923737643141094294132339487485825385020267906067576954082755391407282654157550370959632716745432484408594443316693657390339 : Int) * 1099511627776 < ((931221253219 : Int)+1) * 21592110157214266452827018754651384040864898841315078758683702564381229810777753943561666288994943824600318180050592381565559321950489368987721531392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3859003915760334419910472134744754809548525840409070613462242788702039409755339837325678748133771820000886111166715042449757405157443310034394026873592488413513893543935 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogP6) / ((1 : Rat) - (q11EdgeS002G011082P05LogY ^ 2))))) + ((q11EdgeS002G011082P05LogK : Rat) * L2.lo))) = N3.frac (931221253219) 1099511627776 := root129_rdn_cert (931221253219 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (21592110157214266452827018754651384040864898841315078758683702564381229810777753943561666288994943824600318180050592381565559321950489368987721531392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((931221253221 : Int)-1) * 21592110157214266452827018754651384040864898841315078758683702564381229810777753943561666288994943824600318180050592381565559321950489368987721531392000000000000000000000 < (18287238963494311633717628188964928333344255762409666821165602181764890893178154840747205053238111791830176025089535377624016808666439231665471151392646229110547101577981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14961195040902839811865721628806599388367124153171284938755652248068072693841448218990753368048738265342218630056991231433178449255901906461573603205880305924707509600255 rfl
  have hInt118 : (18287238963494311633717628188964928333344255762409666821165602181764890893178154840747205053238111791830176025089535377624016808666439231665471151392646229110547101577981 : Int) * 1099511627776 ≤ (931221253221 : Int) * 21592110157214266452827018754651384040864898841315078758683702564381229810777753943561666288994943824600318180050592381565559321950489368987721531392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6630915116311426640961297125844784652497774688143793819928050316313157116936305724570912920946205559258099549993601150132380872694587462526147928186119694075292490399744 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogP6) / ((1 : Rat) - (q11EdgeS002G011082P05LogY ^ 2))))) + ((q11EdgeS002G011082P05LogUp - q11EdgeS002G011082P05LogDown) / q11EdgeS002G011082P05LogDown)) + ((q11EdgeS002G011082P05LogK : Rat) * L2.hi))) = N3.frac (931221253221) 1099511627776 := root129_rup_cert (931221253221 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G011082P05LogPositive.lo = N3.frac (931221253219) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G011082P05LogPositive.hi = N3.frac (931221253221) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (931221253219 : Int) * 1099511627776 = (931221253219 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogP6) / ((1 : Rat) - (q11EdgeS002G011082P05LogY ^ 2))))) + ((q11EdgeS002G011082P05LogK : Rat) * L2.lo))) = q11EdgeS002G011082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (931221253221 : Int) * 1099511627776 = (931221253221 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G011082P05LogY * q11EdgeS002G011082P05LogP6) / ((1 : Rat) - (q11EdgeS002G011082P05LogY ^ 2))))) + ((q11EdgeS002G011082P05LogUp - q11EdgeS002G011082P05LogDown) / q11EdgeS002G011082P05LogDown)) + ((q11EdgeS002G011082P05LogK : Rat) * L2.hi))) = q11EdgeS002G011082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G011082P05LogValue : QI := ⟨((931221253219 : Rat) / 1099511627776), ((931221253221 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G011082P05LogValue_exact : logI q11EdgeS002G011082P05LogArgument = q11EdgeS002G011082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G011082P05LogArgument q11EdgeS002G011082P05LogK q11EdgeS002G011082P05LogPositive q11EdgeS002G011082P05LogValue q11EdgeS002G011082P05LogK_exact q11EdgeS002G011082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P05LogArgument = N3.frac (3594373933543107928657063320249222642649) (1540996108154574555704275872904506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1540996108154574555704275872904506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1540996108154574555704275872904506249999 rfl
  have hInt7 : (0 : Int) * 1540996108154574555704275872904506250000 < (3594373933543107928657063320249222642649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3594373933543107928657063320249222642648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G011082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P05LogPositive.lo = N3.frac (931221253219) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G011082P05LogPositive.hi = N3.frac (931221253221) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G011082P05LogValue.lo = N3.frac (931221253219) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G011082P05LogValue.hi = N3.frac (931221253221) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (931221253219 : Int) * 1099511627776 = (931221253219 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G011082P05LogPositive.lo = q11EdgeS002G011082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (931221253221 : Int) * 1099511627776 = (931221253221 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G011082P05LogPositive.hi = q11EdgeS002G011082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G011082P05AtanMagnitude : Rat := ((59622425031150869093 : Rat) / 6288113146875000000)
def q11EdgeS002G011082P05AtanReduced : Rat := ((6288113146875000000 : Rat) / 59622425031150869093)
def q11EdgeS002G011082P05AtanRatio : Rat := ((6288113146875000000 : Rat) / 59622425031150869093)
def q11EdgeS002G011082P05AtanDown : Rat := ((115960622503 : Rat) / 1099511627776)
def q11EdgeS002G011082P05AtanUp : Rat := ((14495077813 : Rat) / 137438953472)
def q11EdgeS002G011082P05AtanIndex : Nat := 0
theorem q11EdgeS002G011082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G011082P05AtanArgument = q11EdgeS002G011082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G011082P05AtanArgument = N3.frac (59622425031150869093) (6288113146875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6288113146875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6288113146874999999 rfl
  have hInt5 : (0 : Int) * 6288113146875000000 ≤ (59622425031150869093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59622425031150869093 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G011082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G011082P05AtanMagnitude = N3.frac (59622425031150869093) (6288113146875000000) := rfl
  have hInt8 : (6288113146875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6288113146875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59622425031150869093 : Int) * 6288113146875000000 = (59622425031150869093 : Int) * 6288113146875000000 := rfl
  have hBridge11 : q11EdgeS002G011082P05AtanArgument = q11EdgeS002G011082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G011082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G011082P05AtanMagnitude = q11EdgeS002G011082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G011082P05AtanMagnitude = N3.frac (59622425031150869093) (6288113146875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6288113146875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6288113146874999999 rfl
  have hInt5 : (1 : Int) * 6288113146875000000 < (59622425031150869093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53334311884275869092 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G011082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6288113146875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59622425031150869093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59622425031150869093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6288113146875000000 * (59622425031150869093 : Int) = (6288113146875000000 : Int) * 1 * (59622425031150869093 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G011082P05AtanMagnitude) = N3.frac (6288113146875000000) (59622425031150869093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G011082P05AtanReduced = N3.frac (6288113146875000000) (59622425031150869093) := rfl
  have hInt14 : (59622425031150869093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (59622425031150869093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6288113146875000000 : Int) * 59622425031150869093 = (6288113146875000000 : Int) * 59622425031150869093 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G011082P05AtanMagnitude) = q11EdgeS002G011082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G011082P05AtanIndex_exact : atIdx q11EdgeS002G011082P05AtanReduced = q11EdgeS002G011082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G011082P05AtanReduced = N3.frac (6288113146875000000) (59622425031150869093) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (59622425031150869093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59622425031150869092 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6288113146875000000 : Int) * 8 < (1 : Int) * 59622425031150869093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9317519856150869092 rfl
  have hBridge13 : q11EdgeS002G011082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G011082P05AtanIndex]
theorem q11EdgeS002G011082P05AtanRatio_exact : (q11EdgeS002G011082P05AtanReduced - (q11EdgeS002G011082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G011082P05AtanReduced * ((q11EdgeS002G011082P05AtanIndex : Rat) / 4)) = q11EdgeS002G011082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G011082P05AtanReduced = N3.frac (6288113146875000000) (59622425031150869093) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G011082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G011082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G011082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G011082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (59622425031150869093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59622425031150869093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6288113146875000000 : Int) * 1 - (0 : Int) * 59622425031150869093) * (59622425031150869093 : Int) = (6288113146875000000 : Int) * 59622425031150869093 * 1 := rfl
  have hBridge16 : (q11EdgeS002G011082P05AtanReduced - ((q11EdgeS002G011082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (6288113146875000000) (59622425031150869093) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (59622425031150869093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6288113146875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 59622425031150869093 * 1 := rfl
  have hBridge22 : (q11EdgeS002G011082P05AtanReduced * ((q11EdgeS002G011082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G011082P05AtanReduced * ((q11EdgeS002G011082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59622425031150869093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59622425031150869093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6288113146875000000 : Int) * 1 * (59622425031150869093 : Int) = (6288113146875000000 : Int) * 59622425031150869093 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P05AtanReduced - ((q11EdgeS002G011082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P05AtanReduced * ((q11EdgeS002G011082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6288113146875000000) (59622425031150869093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G011082P05AtanRatio = N3.frac (6288113146875000000) (59622425031150869093) := rfl
  have hInt35 : (59622425031150869093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (59622425031150869093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6288113146875000000 : Int) * 59622425031150869093 = (6288113146875000000 : Int) * 59622425031150869093 := rfl
  have hBridge38 : ((q11EdgeS002G011082P05AtanReduced - ((q11EdgeS002G011082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G011082P05AtanReduced * ((q11EdgeS002G011082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G011082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G011082P05AtanDown_exact : rdn q11EdgeS002G011082P05AtanRatio = q11EdgeS002G011082P05AtanDown := by
  have hBridge1 : q11EdgeS002G011082P05AtanRatio = N3.frac (6288113146875000000) (59622425031150869093) := rfl
  have hInt2 : 0 < (59622425031150869093 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (115960622503 : Int) * 59622425031150869093 ≤ (6288113146875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9493071066257000221 rfl
  have hInt4 : (6288113146875000000 : Int) * 1099511627776 < ((115960622503 : Int)+1) * 59622425031150869093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50129353964893868871 rfl
  have hBridge5 : (rdn q11EdgeS002G011082P05AtanRatio) = N3.frac (115960622503) 1099511627776 := root129_rdn_cert (115960622503 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115960622503 : Int) * 1099511627776 = (115960622503 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G011082P05AtanRatio) = q11EdgeS002G011082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G011082P05AtanUp_exact : rup q11EdgeS002G011082P05AtanRatio = q11EdgeS002G011082P05AtanUp := by
  have hBridge1 : q11EdgeS002G011082P05AtanRatio = N3.frac (6288113146875000000) (59622425031150869093) := rfl
  have hInt2 : 0 < (59622425031150869093 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((115960622504 : Int)-1) * 59622425031150869093 < (6288113146875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9493071066257000220 rfl
  have hInt4 : (6288113146875000000 : Int) * 1099511627776 ≤ (115960622504 : Int) * 59622425031150869093 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50129353964893868872 rfl
  have hBridge5 : (rup q11EdgeS002G011082P05AtanRatio) = N3.frac (115960622504) 1099511627776 := root129_rup_cert (115960622504 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G011082P05AtanUp = N3.frac (14495077813) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115960622504 : Int) * 137438953472 = (14495077813 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G011082P05AtanRatio) = q11EdgeS002G011082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G011082P05AtanH0 : Rat := ((810412835383795339840481648029865226478549428752854735076842875229157443884743428973344330941378194934646327513478338724543 : Rat) / (315 * 2 ^ 400))
def q11EdgeS002G011082P05AtanH1 : Rat := ((222793639795233380342286661853446832225876839003340787780985418858155960464904816011248823502020433 : Rat) / (315 * 2 ^ 320))
def q11EdgeS002G011082P05AtanH2 : Rat := ((110434578557821449693548669301431354930704059866790351173172173046517562783 : Rat) / (315 * 2 ^ 240))
def q11EdgeS002G011082P05AtanH3 : Rat := ((13040756486889993346038928936264159640457471059069 : Rat) / (63 * 2 ^ 160))
def q11EdgeS002G011082P05AtanH4 : Rat := ((1197923838365397408354805 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G011082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G011082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G011082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G011082P05AtanP1 : Rat := ((13446865971283269985009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G011082P05AtanP2 : Rat := ((180818204449655959885126646341884999084730081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G011082P05AtanP3 : Rat := ((2431438160402619879700458910571912356659155280298507119765681355729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G011082P05AtanP4 : Rat := ((32695223060397582370839775268380254796162536469138262888451123420842540323089024626266561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G011082P05AtanP5 : Rat := ((439648282394376303459299611009437466325842556759722360985105791944008518390392426045995717908550691562107984049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G011082P05AtanP6 : Rat := ((5911891527862076279118713096883162261441713556839591002701017896338147087434153973105848663291881932451460030967623808012999441121441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G011082P05AtanH6_exact : hsum (-q11EdgeS002G011082P05AtanDown ^ 2) 6 0 = q11EdgeS002G011082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115960622503 : Int) * (115960622503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05AtanDown ^ 2) = (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) := pow_two q11EdgeS002G011082P05AtanDown
  have hBridge8 : (q11EdgeS002G011082P05AtanDown ^ 2) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P05AtanDown ^ 2)) = N3.frac (-13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G011082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G011082P05AtanH5_exact : hsum (-q11EdgeS002G011082P05AtanDown ^ 2) 5 1 = q11EdgeS002G011082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115960622503 : Int) * (115960622503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05AtanDown ^ 2) = (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) := pow_two q11EdgeS002G011082P05AtanDown
  have hBridge8 : (q11EdgeS002G011082P05AtanDown ^ 2) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P05AtanDown ^ 2)) = N3.frac (-13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13446865971283269985009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH6)) = q11EdgeS002G011082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P05AtanDown ^ 2) 5 0 q11EdgeS002G011082P05AtanH6 q11EdgeS002G011082P05AtanH5 q11EdgeS002G011082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f0a75c100b35189b : q11EdgeS002G011082P05AtanH4 = N3.frac (1197923838365397408354805) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanH4_exact : hsum (-q11EdgeS002G011082P05AtanDown ^ 2) 4 2 = q11EdgeS002G011082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115960622503 : Int) * (115960622503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05AtanDown ^ 2) = (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) := pow_two q11EdgeS002G011082P05AtanDown
  have hBridge8 : (q11EdgeS002G011082P05AtanDown ^ 2) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P05AtanDown ^ 2)) = N3.frac (-13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P05AtanH4 = N3.frac (1197923838365397408354805) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0a75c100b35189b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-13446865971283269985009 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1222442361025751816819 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH5) = N3.frac (-1222442361025751816819) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1222442361025751816819 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1197923838365397408354805 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH5)) = N3.frac (1197923838365397408354805) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1197923838365397408354805 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1197923838365397408354805 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH5)) = q11EdgeS002G011082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P05AtanDown ^ 2) 4 1 q11EdgeS002G011082P05AtanH5 q11EdgeS002G011082P05AtanH4 q11EdgeS002G011082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e7a1fc809dd00e90 : q11EdgeS002G011082P05AtanH3 = N3.frac (13040756486889993346038928936264159640457471059069) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanH3_exact : hsum (-q11EdgeS002G011082P05AtanDown ^ 2) 3 3 = q11EdgeS002G011082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115960622503 : Int) * (115960622503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05AtanDown ^ 2) = (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) := pow_two q11EdgeS002G011082P05AtanDown
  have hBridge8 : (q11EdgeS002G011082P05AtanDown ^ 2) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P05AtanDown ^ 2)) = N3.frac (-13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P05AtanH3 = N3.frac (13040756486889993346038928936264159640457471059069) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7a1fc809dd00e90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P05AtanH4 = N3.frac (1197923838365397408354805) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0a75c100b35189b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-13446865971283269985009 : Int) * (1197923838365397408354805 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-16108321298304702542033508311769648063703118245 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH4) = N3.frac (-16108321298304702542033508311769648063703118245) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-16108321298304702542033508311769648063703118245 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13040756486889993346038928936264159640457471059069 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH4)) = N3.frac (13040756486889993346038928936264159640457471059069) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13040756486889993346038928936264159640457471059069 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13040756486889993346038928936264159640457471059069 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH4)) = q11EdgeS002G011082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P05AtanDown ^ 2) 3 2 q11EdgeS002G011082P05AtanH4 q11EdgeS002G011082P05AtanH3 q11EdgeS002G011082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3d4cba18f62b0914 : q11EdgeS002G011082P05AtanH2 = N3.frac (110434578557821449693548669301431354930704059866790351173172173046517562783) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanH2_exact : hsum (-q11EdgeS002G011082P05AtanDown ^ 2) 2 4 = q11EdgeS002G011082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115960622503 : Int) * (115960622503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05AtanDown ^ 2) = (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) := pow_two q11EdgeS002G011082P05AtanDown
  have hBridge8 : (q11EdgeS002G011082P05AtanDown ^ 2) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P05AtanDown ^ 2)) = N3.frac (-13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P05AtanH2 = N3.frac (110434578557821449693548669301431354930704059866790351173172173046517562783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d4cba18f62b0914
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P05AtanH3 = N3.frac (13040756486889993346038928936264159640457471059069) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7a1fc809dd00e90
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-13446865971283269985009 : Int) * (13040756486889993346038928936264159640457471059069 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-175357304643352614039814649074502313285485127274728637697803526983496621 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH3) = N3.frac (-175357304643352614039814649074502313285485127274728637697803526983496621) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-175357304643352614039814649074502313285485127274728637697803526983496621 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110434578557821449693548669301431354930704059866790351173172173046517562783 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH3)) = N3.frac (110434578557821449693548669301431354930704059866790351173172173046517562783) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110434578557821449693548669301431354930704059866790351173172173046517562783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110434578557821449693548669301431354930704059866790351173172173046517562783 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH3)) = q11EdgeS002G011082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P05AtanDown ^ 2) 2 3 q11EdgeS002G011082P05AtanH3 q11EdgeS002G011082P05AtanH2 q11EdgeS002G011082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4d597567a2a3069d : q11EdgeS002G011082P05AtanH1 = N3.frac (222793639795233380342286661853446832225876839003340787780985418858155960464904816011248823502020433) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanH1_exact : hsum (-q11EdgeS002G011082P05AtanDown ^ 2) 1 5 = q11EdgeS002G011082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115960622503 : Int) * (115960622503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05AtanDown ^ 2) = (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) := pow_two q11EdgeS002G011082P05AtanDown
  have hBridge8 : (q11EdgeS002G011082P05AtanDown ^ 2) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P05AtanDown ^ 2)) = N3.frac (-13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P05AtanH1 = N3.frac (222793639795233380342286661853446832225876839003340787780985418858155960464904816011248823502020433) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d597567a2a3069d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P05AtanH2 = N3.frac (110434578557821449693548669301431354930704059866790351173172173046517562783) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d4cba18f62b0914
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-13446865971283269985009 : Int) * (110434578557821449693548669301431354930704059866790351173172173046517562783 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-1484998976462178309190617294356139807407135844107753063453949963177110742062441741162195626320047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH2) = N3.frac (-1484998976462178309190617294356139807407135844107753063453949963177110742062441741162195626320047) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-1484998976462178309190617294356139807407135844107753063453949963177110742062441741162195626320047 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (222793639795233380342286661853446832225876839003340787780985418858155960464904816011248823502020433 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH2)) = N3.frac (222793639795233380342286661853446832225876839003340787780985418858155960464904816011248823502020433) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (222793639795233380342286661853446832225876839003340787780985418858155960464904816011248823502020433 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (222793639795233380342286661853446832225876839003340787780985418858155960464904816011248823502020433 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH2)) = q11EdgeS002G011082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P05AtanDown ^ 2) 1 4 q11EdgeS002G011082P05AtanH2 q11EdgeS002G011082P05AtanH1 q11EdgeS002G011082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_33d2696bb06094b4 : q11EdgeS002G011082P05AtanH0 = N3.frac (810412835383795339840481648029865226478549428752854735076842875229157443884743428973344330941378194934646327513478338724543) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanH0_exact : hsum (-q11EdgeS002G011082P05AtanDown ^ 2) 0 6 = q11EdgeS002G011082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (115960622503 : Int) * (115960622503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G011082P05AtanDown ^ 2) = (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) := pow_two q11EdgeS002G011082P05AtanDown
  have hBridge8 : (q11EdgeS002G011082P05AtanDown ^ 2) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G011082P05AtanDown ^ 2)) = N3.frac (-13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G011082P05AtanH0 = N3.frac (810412835383795339840481648029865226478549428752854735076842875229157443884743428973344330941378194934646327513478338724543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33d2696bb06094b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G011082P05AtanH1 = N3.frac (222793639795233380342286661853446832225876839003340787780985418858155960464904816011248823502020433) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d597567a2a3069d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-13446865971283269985009 : Int) * (222793639795233380342286661853446832225876839003340787780985418858155960464904816011248823502020433 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-2995876213580865901132891151083513935307895988350671464814822081146557050561547334993955341865221967663171657937121688897 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH1) = N3.frac (-2995876213580865901132891151083513935307895988350671464814822081146557050561547334993955341865221967663171657937121688897) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-2995876213580865901132891151083513935307895988350671464814822081146557050561547334993955341865221967663171657937121688897 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (810412835383795339840481648029865226478549428752854735076842875229157443884743428973344330941378194934646327513478338724543 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH1)) = N3.frac (810412835383795339840481648029865226478549428752854735076842875229157443884743428973344330941378194934646327513478338724543) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (810412835383795339840481648029865226478549428752854735076842875229157443884743428973344330941378194934646327513478338724543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (810412835383795339840481648029865226478549428752854735076842875229157443884743428973344330941378194934646327513478338724543 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G011082P05AtanDown ^ 2)) * q11EdgeS002G011082P05AtanH1)) = q11EdgeS002G011082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G011082P05AtanDown ^ 2) 0 5 q11EdgeS002G011082P05AtanH1 q11EdgeS002G011082P05AtanH0 q11EdgeS002G011082P05AtanH1_exact hBridge33
theorem q11EdgeS002G011082P05AtanP0_exact : (q11EdgeS002G011082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G011082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G011082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G011082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_090d627a7461293b : q11EdgeS002G011082P05AtanP1 = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanP1_exact : (q11EdgeS002G011082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G011082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G011082P05AtanP1 = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_090d627a7461293b
  have hBridge2 : q11EdgeS002G011082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115960622503 : Int) * (115960622503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P05AtanDown ^ 2) = (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) := pow_two q11EdgeS002G011082P05AtanDown
  have hBridge10 : (q11EdgeS002G011082P05AtanDown ^ 2) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13446865971283269985009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P05AtanP0 * (q11EdgeS002G011082P05AtanDown ^ 2)) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13446865971283269985009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13446865971283269985009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P05AtanP0 * (q11EdgeS002G011082P05AtanDown ^ 2)) = q11EdgeS002G011082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P05AtanDown ^ 2) 0 q11EdgeS002G011082P05AtanP0 q11EdgeS002G011082P05AtanP1 q11EdgeS002G011082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2b47d4e091afbe34 : q11EdgeS002G011082P05AtanP2 = N3.frac (180818204449655959885126646341884999084730081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanP2_exact : (q11EdgeS002G011082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G011082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G011082P05AtanP2 = N3.frac (180818204449655959885126646341884999084730081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b47d4e091afbe34
  have hBridge2 : q11EdgeS002G011082P05AtanP1 = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_090d627a7461293b
  have hBridge3 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115960622503 : Int) * (115960622503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P05AtanDown ^ 2) = (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) := pow_two q11EdgeS002G011082P05AtanDown
  have hBridge10 : (q11EdgeS002G011082P05AtanDown ^ 2) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13446865971283269985009 : Int) * (13446865971283269985009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (180818204449655959885126646341884999084730081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P05AtanP1 * (q11EdgeS002G011082P05AtanDown ^ 2)) = N3.frac (180818204449655959885126646341884999084730081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180818204449655959885126646341884999084730081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (180818204449655959885126646341884999084730081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P05AtanP1 * (q11EdgeS002G011082P05AtanDown ^ 2)) = q11EdgeS002G011082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P05AtanDown ^ 2) 1 q11EdgeS002G011082P05AtanP1 q11EdgeS002G011082P05AtanP2 q11EdgeS002G011082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2cd31c0b5b26dc40 : q11EdgeS002G011082P05AtanP3 = N3.frac (2431438160402619879700458910571912356659155280298507119765681355729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanP3_exact : (q11EdgeS002G011082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G011082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G011082P05AtanP3 = N3.frac (2431438160402619879700458910571912356659155280298507119765681355729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2cd31c0b5b26dc40
  have hBridge2 : q11EdgeS002G011082P05AtanP2 = N3.frac (180818204449655959885126646341884999084730081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2b47d4e091afbe34
  have hBridge3 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115960622503 : Int) * (115960622503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P05AtanDown ^ 2) = (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) := pow_two q11EdgeS002G011082P05AtanDown
  have hBridge10 : (q11EdgeS002G011082P05AtanDown ^ 2) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180818204449655959885126646341884999084730081 : Int) * (13446865971283269985009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2431438160402619879700458910571912356659155280298507119765681355729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P05AtanP2 * (q11EdgeS002G011082P05AtanDown ^ 2)) = N3.frac (2431438160402619879700458910571912356659155280298507119765681355729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2431438160402619879700458910571912356659155280298507119765681355729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2431438160402619879700458910571912356659155280298507119765681355729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P05AtanP2 * (q11EdgeS002G011082P05AtanDown ^ 2)) = q11EdgeS002G011082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P05AtanDown ^ 2) 2 q11EdgeS002G011082P05AtanP2 q11EdgeS002G011082P05AtanP3 q11EdgeS002G011082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_abce4574db4678e4 : q11EdgeS002G011082P05AtanP4 = N3.frac (32695223060397582370839775268380254796162536469138262888451123420842540323089024626266561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanP4_exact : (q11EdgeS002G011082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G011082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G011082P05AtanP4 = N3.frac (32695223060397582370839775268380254796162536469138262888451123420842540323089024626266561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_abce4574db4678e4
  have hBridge2 : q11EdgeS002G011082P05AtanP3 = N3.frac (2431438160402619879700458910571912356659155280298507119765681355729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2cd31c0b5b26dc40
  have hBridge3 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115960622503 : Int) * (115960622503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P05AtanDown ^ 2) = (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) := pow_two q11EdgeS002G011082P05AtanDown
  have hBridge10 : (q11EdgeS002G011082P05AtanDown ^ 2) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2431438160402619879700458910571912356659155280298507119765681355729 : Int) * (13446865971283269985009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (32695223060397582370839775268380254796162536469138262888451123420842540323089024626266561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P05AtanP3 * (q11EdgeS002G011082P05AtanDown ^ 2)) = N3.frac (32695223060397582370839775268380254796162536469138262888451123420842540323089024626266561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32695223060397582370839775268380254796162536469138262888451123420842540323089024626266561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (32695223060397582370839775268380254796162536469138262888451123420842540323089024626266561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P05AtanP3 * (q11EdgeS002G011082P05AtanDown ^ 2)) = q11EdgeS002G011082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P05AtanDown ^ 2) 3 q11EdgeS002G011082P05AtanP3 q11EdgeS002G011082P05AtanP4 q11EdgeS002G011082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_68933ac6204126c6 : q11EdgeS002G011082P05AtanP5 = N3.frac (439648282394376303459299611009437466325842556759722360985105791944008518390392426045995717908550691562107984049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanP5_exact : (q11EdgeS002G011082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G011082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G011082P05AtanP5 = N3.frac (439648282394376303459299611009437466325842556759722360985105791944008518390392426045995717908550691562107984049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68933ac6204126c6
  have hBridge2 : q11EdgeS002G011082P05AtanP4 = N3.frac (32695223060397582370839775268380254796162536469138262888451123420842540323089024626266561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_abce4574db4678e4
  have hBridge3 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115960622503 : Int) * (115960622503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P05AtanDown ^ 2) = (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) := pow_two q11EdgeS002G011082P05AtanDown
  have hBridge10 : (q11EdgeS002G011082P05AtanDown ^ 2) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32695223060397582370839775268380254796162536469138262888451123420842540323089024626266561 : Int) * (13446865971283269985009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (439648282394376303459299611009437466325842556759722360985105791944008518390392426045995717908550691562107984049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P05AtanP4 * (q11EdgeS002G011082P05AtanDown ^ 2)) = N3.frac (439648282394376303459299611009437466325842556759722360985105791944008518390392426045995717908550691562107984049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (439648282394376303459299611009437466325842556759722360985105791944008518390392426045995717908550691562107984049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (439648282394376303459299611009437466325842556759722360985105791944008518390392426045995717908550691562107984049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P05AtanP4 * (q11EdgeS002G011082P05AtanDown ^ 2)) = q11EdgeS002G011082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P05AtanDown ^ 2) 4 q11EdgeS002G011082P05AtanP4 q11EdgeS002G011082P05AtanP5 q11EdgeS002G011082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_878301996a3ee910 : q11EdgeS002G011082P05AtanP6 = N3.frac (5911891527862076279118713096883162261441713556839591002701017896338147087434153973105848663291881932451460030967623808012999441121441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanP6_exact : (q11EdgeS002G011082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G011082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G011082P05AtanP6 = N3.frac (5911891527862076279118713096883162261441713556839591002701017896338147087434153973105848663291881932451460030967623808012999441121441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_878301996a3ee910
  have hBridge2 : q11EdgeS002G011082P05AtanP5 = N3.frac (439648282394376303459299611009437466325842556759722360985105791944008518390392426045995717908550691562107984049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_68933ac6204126c6
  have hBridge3 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (115960622503 : Int) * (115960622503 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13446865971283269985009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G011082P05AtanDown ^ 2) = (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanDown) := pow_two q11EdgeS002G011082P05AtanDown
  have hBridge10 : (q11EdgeS002G011082P05AtanDown ^ 2) = N3.frac (13446865971283269985009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (439648282394376303459299611009437466325842556759722360985105791944008518390392426045995717908550691562107984049 : Int) * (13446865971283269985009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5911891527862076279118713096883162261441713556839591002701017896338147087434153973105848663291881932451460030967623808012999441121441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G011082P05AtanP5 * (q11EdgeS002G011082P05AtanDown ^ 2)) = N3.frac (5911891527862076279118713096883162261441713556839591002701017896338147087434153973105848663291881932451460030967623808012999441121441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5911891527862076279118713096883162261441713556839591002701017896338147087434153973105848663291881932451460030967623808012999441121441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5911891527862076279118713096883162261441713556839591002701017896338147087434153973105848663291881932451460030967623808012999441121441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G011082P05AtanP5 * (q11EdgeS002G011082P05AtanDown ^ 2)) = q11EdgeS002G011082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G011082P05AtanDown ^ 2) 5 q11EdgeS002G011082P05AtanP5 q11EdgeS002G011082P05AtanP6 q11EdgeS002G011082P05AtanP5_exact hBridge19
def q11EdgeS002G011082P05AtanSeries : QI := ⟨((1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907 : Rat) / (4095 * 2 ^ 520)), ((1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G011082P05AtanShifted : QI := ⟨((1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907 : Rat) / (4095 * 2 ^ 520)), ((1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS002G011082P05AtanPositive : QI := ⟨((392945671924777680617087997924781993779250785860831505975002895304370638775341466726247183879845742539738161292032859814877784353770768235101349111496955756214664514594593687 : Rat) / (78105926513671875 * 2 ^ 520)), ((392945671925029745412687348778845942285839325911966010552813931313071171450356380655651613054241975057598042298270603301812374418326569026510425056763450528367397871349474409 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS002G011082P05AtanValue : QI := ⟨((201446912469 : Rat) / 137438953472), ((1611575299755 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_edd065b44f3de039 : q11EdgeS002G011082P05AtanSeries.lo = N3.frac (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_416d46d073cedfd7 : q11EdgeS002G011082P05AtanSeries.hi = N3.frac (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanSeries_exact : atser q11EdgeS002G011082P05AtanRatio = q11EdgeS002G011082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G011082P05AtanRatio q11EdgeS002G011082P05AtanDown q11EdgeS002G011082P05AtanUp q11EdgeS002G011082P05AtanH0 q11EdgeS002G011082P05AtanP6 q11EdgeS002G011082P05AtanSeries
    q11EdgeS002G011082P05AtanDown_exact q11EdgeS002G011082P05AtanUp_exact q11EdgeS002G011082P05AtanH0_exact q11EdgeS002G011082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P05AtanDown = N3.frac (115960622503) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G011082P05AtanUp = N3.frac (14495077813) (137438953472) := rfl
  have hBridge6 : q11EdgeS002G011082P05AtanH0 = N3.frac (810412835383795339840481648029865226478549428752854735076842875229157443884743428973344330941378194934646327513478338724543) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_33d2696bb06094b4
  have hBridge7 : q11EdgeS002G011082P05AtanP6 = N3.frac (5911891527862076279118713096883162261441713556839591002701017896338147087434153973105848663291881932451460030967623808012999441121441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_878301996a3ee910
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (115960622503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115960622503 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G011082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (115960622503 : Int) * (810412835383795339840481648029865226478549428752854735076842875229157443884743428973344330941378194934646327513478338724543 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (93975976875526172526652688624890515197645670334636082017841849351493455969071138608187774809728259485372069540605764281304297324191129 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanH0) = N3.frac (93975976875526172526652688624890515197645670334636082017841849351493455969071138608187774809728259485372069540605764281304297324191129) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (115960622503 : Int) * (5911891527862076279118713096883162261441713556839591002701017896338147087434153973105848663291881932451460030967623808012999441121441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (685546621741098134052675950950830444895938338302133245989127989651115060444440863744504931305437074073449902022229314215910774708633394780386823 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanP6) = N3.frac (685546621741098134052675950950830444895938338302133245989127989651115060444440863744504931305437074073449902022229314215910774708633394780386823) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (685546621741098134052675950950830444895938338302133245989127989651115060444440863744504931305437074073449902022229314215910774708633394780386823 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (685546621741098134052675950950830444895938338302133245989127989651115060444440863744504931305437074073449902022229314215910774708633394780386823 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanP6) / (13 : Rat)) = N3.frac (685546621741098134052675950950830444895938338302133245989127989651115060444440863744504931305437074073449902022229314215910774708633394780386823) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((93975976875526172526652688624890515197645670334636082017841849351493455969071138608187774809728259485372069540605764281304297324191129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (685546621741098134052675950950830444895938338302133245989127989651115060444440863744504931305437074073449902022229314215910774708633394780386823 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanH0) - ((q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanP6) / (13 : Rat))) = N3.frac (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((93975976875526172526652688624890515197645670334636082017841849351493455969071138608187774809728259485372069540605764281304297324191129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (685546621741098134052675950950830444895938338302133245989127989651115060444440863744504931305437074073449902022229314215910774708633394780386823 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1476929803288517858915941469788762211502446966148036468656045364869868228813327521201302514872639134106434198264481568349612104852179052052929197453226551114397 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanH0) + ((q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanP6) / (13 : Rat))) = N3.frac (1476929803288517858915941469788762211502446966148036468656045364869868228813327521201302514872639134106434198264481568349612104852179052052929197453226551114397) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14495077813 : Int) * 1099511627776 - (115960622503 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G011082P05AtanUp - q11EdgeS002G011082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((1476929803288517858915941469788762211502446966148036468656045364869868228813327521201302514872639134106434198264481568349612104852179052052929197453226551114397 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanH0) + ((q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P05AtanUp - q11EdgeS002G011082P05AtanDown)) = N3.frac (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G011082P05AtanSeries.lo = N3.frac (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edd065b44f3de039
  have hBridge52 : q11EdgeS002G011082P05AtanSeries.hi = N3.frac (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_416d46d073cedfd7
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanH0) - ((q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanP6) / (13 : Rat))) = q11EdgeS002G011082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanH0) + ((q11EdgeS002G011082P05AtanDown * q11EdgeS002G011082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G011082P05AtanUp - q11EdgeS002G011082P05AtanDown)) = q11EdgeS002G011082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_34b509e47c604de3 : q11EdgeS002G011082P05AtanShifted.lo = N3.frac (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8da8833de9456045 : q11EdgeS002G011082P05AtanShifted.hi = N3.frac (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanShifted_exact : atanS q11EdgeS002G011082P05AtanReduced = q11EdgeS002G011082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G011082P05AtanReduced q11EdgeS002G011082P05AtanRatio q11EdgeS002G011082P05AtanIndex q11EdgeS002G011082P05AtanSeries q11EdgeS002G011082P05AtanShifted
    q11EdgeS002G011082P05AtanIndex_exact q11EdgeS002G011082P05AtanRatio_exact q11EdgeS002G011082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P05AtanSeries.lo = N3.frac (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edd065b44f3de039
  have hBridge5 : q11EdgeS002G011082P05AtanSeries.hi = N3.frac (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_416d46d073cedfd7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G011082P05AtanSeries.lo) = N3.frac (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G011082P05AtanSeries.hi) = N3.frac (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G011082P05AtanShifted.lo = N3.frac (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34b509e47c604de3
  have hBridge17 : q11EdgeS002G011082P05AtanShifted.hi = N3.frac (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8da8833de9456045
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G011082P05AtanSeries.lo) = q11EdgeS002G011082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G011082P05AtanSeries.hi) = q11EdgeS002G011082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G011082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_83058140494043ee : q11EdgeS002G011082P05AtanPositive.lo = N3.frac (392945671924777680617087997924781993779250785860831505975002895304370638775341466726247183879845742539738161292032859814877784353770768235101349111496955756214664514594593687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f432bfbdf1d7604 : q11EdgeS002G011082P05AtanPositive.hi = N3.frac (392945671925029745412687348778845942285839325911966010552813931313071171450356380655651613054241975057598042298270603301812374418326569026510425056763450528367397871349474409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G011082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G011082P05AtanPositive_exact : atanP q11EdgeS002G011082P05AtanMagnitude = q11EdgeS002G011082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G011082P05AtanMagnitude q11EdgeS002G011082P05AtanReduced q11EdgeS002G011082P05AtanShifted q11EdgeS002G011082P05AtanPositive
    q11EdgeS002G011082P05AtanReduced_exact q11EdgeS002G011082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P05AtanMagnitude = N3.frac (59622425031150869093) (6288113146875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6288113146875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6288113146874999999 rfl
  have hInt7 : (1 : Int) * 6288113146875000000 < (59622425031150869093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53334311884275869092 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G011082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G011082P05AtanShifted.lo = N3.frac (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34b509e47c604de3
  have hBridge24 : q11EdgeS002G011082P05AtanShifted.hi = N3.frac (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8da8833de9456045
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1476929803301301419229485457976269852158449982170076978050258421732636476562993418471769455087031787598479197886381059632554264972935911513335882981555809385117 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (392945671924777680617087997924781993779250785860831505975002895304370638775341466726247183879845742539738161292032859814877784353770768235101349111496955756214664514594593687 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P05AtanShifted.hi) = N3.frac (392945671924777680617087997924781993779250785860831505975002895304370638775341466726247183879845742539738161292032859814877784353770768235101349111496955756214664514594593687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (1476929803288085964544244577964309025653347942967752027502915020924895078179847318713222517128480095999711772907815294911338100384223028264862758414514907415907 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (392945671925029745412687348778845942285839325911966010552813931313071171450356380655651613054241975057598042298270603301812374418326569026510425056763450528367397871349474409 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P05AtanShifted.lo) = N3.frac (392945671925029745412687348778845942285839325911966010552813931313071171450356380655651613054241975057598042298270603301812374418326569026510425056763450528367397871349474409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G011082P05AtanPositive.lo = N3.frac (392945671924777680617087997924781993779250785860831505975002895304370638775341466726247183879845742539738161292032859814877784353770768235101349111496955756214664514594593687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83058140494043ee
  have hBridge46 : q11EdgeS002G011082P05AtanPositive.hi = N3.frac (392945671925029745412687348778845942285839325911966010552813931313071171450356380655651613054241975057598042298270603301812374418326569026510425056763450528367397871349474409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f432bfbdf1d7604
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (392945671924777680617087997924781993779250785860831505975002895304370638775341466726247183879845742539738161292032859814877784353770768235101349111496955756214664514594593687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (392945671924777680617087997924781993779250785860831505975002895304370638775341466726247183879845742539738161292032859814877784353770768235101349111496955756214664514594593687 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G011082P05AtanShifted.hi) = q11EdgeS002G011082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (392945671925029745412687348778845942285839325911966010552813931313071171450356380655651613054241975057598042298270603301812374418326569026510425056763450528367397871349474409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (392945671925029745412687348778845942285839325911966010552813931313071171450356380655651613054241975057598042298270603301812374418326569026510425056763450528367397871349474409 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G011082P05AtanShifted.lo) = q11EdgeS002G011082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G011082P05AtanValue_exact : atanI q11EdgeS002G011082P05AtanArgument = q11EdgeS002G011082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G011082P05AtanArgument q11EdgeS002G011082P05AtanMagnitude q11EdgeS002G011082P05AtanPositive q11EdgeS002G011082P05AtanValue
    q11EdgeS002G011082P05AtanMagnitude_exact q11EdgeS002G011082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P05AtanArgument = N3.frac (59622425031150869093) (6288113146875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6288113146875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6288113146874999999 rfl
  have hInt7 : (0 : Int) * 6288113146875000000 ≤ (59622425031150869093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59622425031150869093 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G011082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G011082P05AtanPositive.lo = N3.frac (392945671924777680617087997924781993779250785860831505975002895304370638775341466726247183879845742539738161292032859814877784353770768235101349111496955756214664514594593687) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83058140494043ee
  have hBridge10 : q11EdgeS002G011082P05AtanPositive.hi = N3.frac (392945671925029745412687348778845942285839325911966010552813931313071171450356380655651613054241975057598042298270603301812374418326569026510425056763450528367397871349474409) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1f432bfbdf1d7604
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1611575299752 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (392945671924777680617087997924781993779250785860831505975002895304370638775341466726247183879845742539738161292032859814877784353770768235101349111496955756214664514594593687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 259212030865782679492576810475790764860953071594183362518334721906702238214303947278341181685624373487277903973409427280324670310721297515910090509252619723646613522703450112 rfl
  have hInt13 : (392945671924777680617087997924781993779250785860831505975002895304370638775341466726247183879845742539738161292032859814877784353770768235101349111496955756214664514594593687 : Int) * 1099511627776 < ((1611575299752 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8878659920911339661503425694389605705589911976743643740346841140371119711238898766598638875867176983379715456637742535330223000386716175157515900317274676353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS002G011082P05AtanPositive.lo) = N3.frac (1611575299752) 1099511627776 := root129_rdn_cert (1611575299752 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1611575299755 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (392945671925029745412687348778845942285839325911966010552813931313071171450356380655651613054241975057598042298270603301812374418326569026510425056763450528367397871349474409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 178823006861620265204185412439956018136508320665202864244375836479141959218526952966938276542029600088816081908397968040334233887399413744426733558919696898041201645584383 rfl
  have hInt17 : (392945671925029745412687348778845942285839325911966010552813931313071171450356380655651613054241975057598042298270603301812374418326569026510425056763450528367397871349474409 : Int) * 1099511627776 ≤ (1611575299755 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 267911867779832398888876050757740414548406475250261803394437187210594215966324319091972882284949520870568803348138771847614559077220614277323179676010974703101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS002G011082P05AtanPositive.hi) = N3.frac (1611575299755) 1099511627776 := root129_rup_cert (1611575299755 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G011082P05AtanValue.lo = N3.frac (201446912469) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G011082P05AtanValue.hi = N3.frac (1611575299755) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1611575299752 : Int) * 137438953472 = (201446912469 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G011082P05AtanPositive.lo) = q11EdgeS002G011082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1611575299755 : Int) * 1099511627776 = (1611575299755 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G011082P05AtanPositive.hi) = q11EdgeS002G011082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G011082P05 : EV := ⟨⟨((-176159587091 : Rat) / 274877906944), ((-704638348361 : Rat) / 1099511627776)⟩, ⟨((931221253219 : Rat) / 2199023255552), ((931221253221 : Rat) / 2199023255552)⟩, ⟨((201446912469 : Rat) / 137438953472), ((1611575299755 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G011082P05AtU_exact : edge q11EdgeS002G011082P05U q11EdgeS002G011082Y = q11EdgeS002G011082P05 := by
  refine q11Edge082_exact q11EdgeS002G011082P05U q11EdgeS002G011082Y q11EdgeS002G011082P05LogArgument q11EdgeS002G011082P05AtanArgument q11EdgeS002G011082P05LogValue q11EdgeS002G011082P05AtanValue q11EdgeS002G011082P05
    q11EdgeS002G011082P05LogArgument_exact q11EdgeS002G011082P05AtanArgument_exact q11EdgeS002G011082P05LogValue_exact q11EdgeS002G011082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G011082P05U = N3.frac (59622425031150869093) (39255523282139222500) := rfl
  have hBridge5 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := rfl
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
  have hInt17 : 0 < (39255523282139222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39255523282139222499 rfl
  have hInt18 : (0 : Int) * 39255523282139222500 ≤ (59622425031150869093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59622425031150869093 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G011082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15702209312855689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15702209312855688 rfl
  have hInt22 : (0 : Int) * 15702209312855689 ≤ (2515245258750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2515245258750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G011082P05LogValue.lo = N3.frac (931221253219) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G011082P05LogValue.hi = N3.frac (931221253221) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (931221253219 : Int) * (2199023255552 : Int) = (931221253219 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.lo) = N3.frac (931221253219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (931221253221 : Int) * (2199023255552 : Int) = (931221253221 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.hi) = N3.frac (931221253221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G011082P05AtanValue.lo = N3.frac (201446912469) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G011082P05AtanValue.hi = N3.frac (1611575299755) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((931221253219 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1267802002333 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1267802002333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59622425031150869093 : Int) * (-1267802002333 : Int) * (86323808606287125276860088320000 : Int) = (-75589429838442251735518563593969 : Int) * 39255523282139222500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.lo) - (1 : Rat))) = N3.frac (-75589429838442251735518563593969) (86323808606287125276860088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134880950947323633245093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2515245258750000 : Int) * (201446912469 : Int) * (134880950947323633245093888 : Int) = (31668024467342406647109375 : Int) * 15702209312855689 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G011082Y * q11EdgeS002G011082P05AtanValue.lo) = N3.frac (31668024467342406647109375) (134880950947323633245093888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134880950947323633245093888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75589429838442251735518563593969 : Int) * 134880950947323633245093888 + (31668024467342406647109375 : Int) * 86323808606287125276860088320000) * (86323808606287125276860088320000 : Int) = (-55321894179343111481368563593969 : Int) * 86323808606287125276860088320000 * 134880950947323633245093888 := rfl
  have hBridge57 : ((q11EdgeS002G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P05AtanValue.lo)) = N3.frac (-55321894179343111481368563593969) (86323808606287125276860088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((931221253221 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1267802002331 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1267802002331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39255523282139222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (59622425031150869093 : Int) * (-1267802002331 : Int) * (86323808606287125276860088320000 : Int) = (-75589429838323006885456261855783 : Int) * 39255523282139222500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.hi) - (1 : Rat))) = N3.frac (-75589429838323006885456261855783) (86323808606287125276860088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15702209312855689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2515245258750000 : Int) * (1611575299755 : Int) * (1079047607578589065960751104 : Int) = (253344195739210861662890625 : Int) * 15702209312855689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G011082Y * q11EdgeS002G011082P05AtanValue.hi) = N3.frac (253344195739210861662890625) (1079047607578589065960751104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079047607578589065960751104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86323808606287125276860088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-75589429838323006885456261855783 : Int) * 1079047607578589065960751104 + (253344195739210861662890625 : Int) * 86323808606287125276860088320000) * (86323808606287125276860088320000 : Int) = (-55321894179186137952425011855783 : Int) * 86323808606287125276860088320000 * 1079047607578589065960751104 := rfl
  have hBridge77 : ((q11EdgeS002G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P05AtanValue.hi)) = N3.frac (-55321894179186137952425011855783) (86323808606287125276860088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86323808606287125276860088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-704638348364 : Int) * 86323808606287125276860088320000 ≤ (-55321894179343111481368563593969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43044522152064808316139581997056 rfl
  have hInt80 : (-55321894179343111481368563593969 : Int) * 1099511627776 < ((-704638348364 : Int)+1) * 86323808606287125276860088320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43279286454222316960720506322943 rfl
  have hBridge81 : (rdn ((q11EdgeS002G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P05AtanValue.lo))) = N3.frac (-704638348364) 1099511627776 := root129_rdn_cert (-704638348364 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86323808606287125276860088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-704638348361 : Int)-1) * 86323808606287125276860088320000 < (-55321894179186137952425011855783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42991125265958179034182442811391 rfl
  have hInt84 : (-55321894179186137952425011855783 : Int) * 1099511627776 ≤ (-704638348361 : Int) * 86323808606287125276860088320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43332683340328946242677645508608 rfl
  have hBridge85 : (rup ((q11EdgeS002G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P05AtanValue.hi))) = N3.frac (-704638348361) 1099511627776 := root129_rup_cert (-704638348361 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G011082P05.g.lo = N3.frac (-176159587091) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-704638348364 : Int) * 274877906944 = (-176159587091 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P05AtanValue.lo))) = q11EdgeS002G011082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G011082P05.g.hi = N3.frac (-704638348361) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-704638348361 : Int) * 1099511627776 = (-704638348361 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G011082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G011082Y * q11EdgeS002G011082P05AtanValue.hi))) = q11EdgeS002G011082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G011082P05.l.lo = N3.frac (931221253219) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (931221253219 : Int) * 2199023255552 = (931221253219 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.lo) = q11EdgeS002G011082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G011082P05.l.hi = N3.frac (931221253221) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (931221253221 : Int) * 2199023255552 = (931221253221 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G011082P05LogValue.hi) = q11EdgeS002G011082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G011082P05.a.lo = N3.frac (201446912469) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (201446912469 : Int) * 137438953472 = (201446912469 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G011082P05AtanValue.lo = q11EdgeS002G011082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G011082P05.a.hi = N3.frac (1611575299755) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1611575299755 : Int) * 1099511627776 = (1611575299755 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G011082P05AtanValue.hi = q11EdgeS002G011082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G011082P05_exact : edge (q11EdgeS002G011082X - pinnedEdge 5) q11EdgeS002G011082Y = q11EdgeS002G011082P05 := by
  rw [q11EdgeS002G011082P05U_exact]
  exact q11EdgeS002G011082P05AtU_exact

end Li2Lean.P0.Q11Data
end
