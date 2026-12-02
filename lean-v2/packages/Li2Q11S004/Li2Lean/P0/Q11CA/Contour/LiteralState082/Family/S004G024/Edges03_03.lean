/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G024.Coordinates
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
def q11EdgeS004G024082P03U : Rat := ((2054660091228503376831 : Rat) / 1471994206361579751250)
def q11EdgeS004G024082P03LogArgument : Rat := ((5676827862463072286031649546465169987602561 : Rat) / 2166766943562057033824582431514011876562500)
def q11EdgeS004G024082P03AtanArgument : Rat := ((2054660091228503376831 : Rat) / 1206316613487500000000)
theorem q11EdgeS004G024082P03U_exact : q11EdgeS004G024082X - pinnedEdge 3 = q11EdgeS004G024082P03U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1471994206361579751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 32 - (20 : Int) * 5887976825446319005000) * (1471994206361579751250 : Int) = (2054660091228503376831 : Int) * 5887976825446319005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G024082X - pinnedEdge 3) = N3.frac (2054660091228503376831) (1471994206361579751250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082P03U = N3.frac (2054660091228503376831) (1471994206361579751250) := rfl
  have hInt9 : (1471994206361579751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1471994206361579751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2054660091228503376831 : Int) * 1471994206361579751250 = (2054660091228503376831 : Int) * 1471994206361579751250 := rfl
  have hBridge12 : (q11EdgeS004G024082X - pinnedEdge 3) = q11EdgeS004G024082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082P03LogArgument_exact : q11EdgeS004G024082P03U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082P03LogArgument := by
  have hBridge1 : q11EdgeS004G024082P03U = N3.frac (2054660091228503376831) (1471994206361579751250) := rfl
  have hInt2 : (1471994206361579751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1471994206361579751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2166766943562057033824582431514011876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2054660091228503376831 : Int) * (2054660091228503376831 : Int) * (2166766943562057033824582431514011876562500 : Int) = (4221628090487121819118993296465169987602561 : Int) * 1471994206361579751250 * 1471994206361579751250 := rfl
  have hBridge6 : (q11EdgeS004G024082P03U * q11EdgeS004G024082P03U) = N3.frac (4221628090487121819118993296465169987602561) (2166766943562057033824582431514011876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03U ^ 2) = (q11EdgeS004G024082P03U * q11EdgeS004G024082P03U) := pow_two q11EdgeS004G024082P03U
  have hBridge8 : (q11EdgeS004G024082P03U ^ 2) = N3.frac (4221628090487121819118993296465169987602561) (2166766943562057033824582431514011876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt10 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965053290790000000 : Int) * (965053290790000000 : Int) * (1386730843879716501647732756168967601 : Int) = (931327854064608298824100000000000000 : Int) * 1177595365089263801 * 1177595365089263801 := rfl
  have hBridge14 : (q11EdgeS004G024082Y * q11EdgeS004G024082Y) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G024082Y ^ 2) = (q11EdgeS004G024082Y * q11EdgeS004G024082Y) := pow_two q11EdgeS004G024082Y
  have hBridge16 : (q11EdgeS004G024082Y ^ 2) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := hBridge15.trans hBridge14
  have hInt17 : (2166766943562057033824582431514011876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2166766943562057033824582431514011876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4221628090487121819118993296465169987602561 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 2166766943562057033824582431514011876562500) * (2166766943562057033824582431514011876562500 : Int) = (5676827862463072286031649546465169987602561 : Int) * 2166766943562057033824582431514011876562500 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082P03U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (5676827862463072286031649546465169987602561) (2166766943562057033824582431514011876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082P03LogArgument = N3.frac (5676827862463072286031649546465169987602561) (2166766943562057033824582431514011876562500) := rfl
  have hInt23 : (2166766943562057033824582431514011876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2166766943562057033824582431514011876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5676827862463072286031649546465169987602561 : Int) * 2166766943562057033824582431514011876562500 = (5676827862463072286031649546465169987602561 : Int) * 2166766943562057033824582431514011876562500 := rfl
  have hBridge26 : ((q11EdgeS004G024082P03U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082P03AtanArgument_exact : q11EdgeS004G024082P03U / q11EdgeS004G024082Y = q11EdgeS004G024082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G024082P03U = N3.frac (2054660091228503376831) (1471994206361579751250) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (1471994206361579751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1206316613487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2054660091228503376831 : Int) * 1177595365089263801 * (1206316613487500000000 : Int) = (2054660091228503376831 : Int) * 1471994206361579751250 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082P03U / q11EdgeS004G024082Y) = N3.frac (2054660091228503376831) (1206316613487500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082P03AtanArgument = N3.frac (2054660091228503376831) (1206316613487500000000) := rfl
  have hInt10 : (1206316613487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1206316613487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2054660091228503376831 : Int) * 1206316613487500000000 = (2054660091228503376831 : Int) * 1206316613487500000000 := rfl
  have hBridge13 : (q11EdgeS004G024082P03U / q11EdgeS004G024082Y) = q11EdgeS004G024082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082P03LogK : Int := 1
def q11EdgeS004G024082P03LogDown : Rat := ((1440334472105 : Rat) / 1099511627776)
def q11EdgeS004G024082P03LogUp : Rat := ((720167236053 : Rat) / 549755813888)
def q11EdgeS004G024082P03LogY : Rat := ((340822844329 : Rat) / 2539846099881)
theorem q11EdgeS004G024082P03LogK_exact : logRed q11EdgeS004G024082P03LogArgument = q11EdgeS004G024082P03LogK := by
  have hBridge1 : q11EdgeS004G024082P03LogArgument = N3.frac (5676827862463072286031649546465169987602561) (2166766943562057033824582431514011876562500) := rfl
  have hInt2 : (2166766943562057033824582431514011876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (257029409544294597545503852256875833845041 : Int) * 5676827862463072286031649546465169987602561 + (-673405009204532371666941924657254029657260 : Int) * 2166766943562057033824582431514011876562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082P03LogArgument.num = (5676827862463072286031649546465169987602561 : Int) ∧ q11EdgeS004G024082P03LogArgument.den = (2166766943562057033824582431514011876562500 : Nat) := N3.canonical hInt2 (257029409544294597545503852256875833845041) (-673405009204532371666941924657254029657260) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5676827862463072286031649546465169987602561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5676827862463072286031649546465169987602561 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5676827862463072286031649546465169987602561 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 2166766943562057033824582431514011876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2166766943562057033824582431514011876562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2166766943562057033824582431514011876562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (2166766943562057033824582431514011876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8667067774248228135298329726056047506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5676827862463072286031649546465169987602561 : Int) * 1 * (8667067774248228135298329726056047506250000 : Int) = (5676827862463072286031649546465169987602561 : Int) * 2166766943562057033824582431514011876562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082P03LogArgument / pow2z (2 : Int)) = N3.frac (5676827862463072286031649546465169987602561) (8667067774248228135298329726056047506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (8667067774248228135298329726056047506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8667067774248228135298329726056047506249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5676827862463072286031649546465169987602561 : Int) * 3 ≤ (4 : Int) * 8667067774248228135298329726056047506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17637787509603695683098370264828680062192317 rfl
  have hBridge42 : (q11EdgeS004G024082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (8667067774248228135298329726056047506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8667067774248228135298329726056047506249999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (5676827862463072286031649546465169987602561 : Int) * 3 < (2 : Int) * 8667067774248228135298329726056047506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303651961107239412501710812716585049692316 rfl
  have hBridge46 : (q11EdgeS004G024082P03LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G024082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5676827862463072286031649546465169987602561 : Int) - (Nat.log2 2166766943562057033824582431514011876562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G024082P03LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS004G024082P03LogDown_exact : rdn (q11EdgeS004G024082P03LogArgument / pow2z q11EdgeS004G024082P03LogK) = q11EdgeS004G024082P03LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G024082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P03LogArgument = N3.frac (5676827862463072286031649546465169987602561) (2166766943562057033824582431514011876562500) := rfl
  have hInt10 : (2166766943562057033824582431514011876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4333533887124114067649164863028023753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5676827862463072286031649546465169987602561 : Int) * 1 * (4333533887124114067649164863028023753125000 : Int) = (5676827862463072286031649546465169987602561 : Int) * 2166766943562057033824582431514011876562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P03LogArgument / pow2z q11EdgeS004G024082P03LogK) = N3.frac (5676827862463072286031649546465169987602561) (4333533887124114067649164863028023753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4333533887124114067649164863028023753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1440334472105 : Int) * 4333533887124114067649164863028023753125000 ≤ (5676827862463072286031649546465169987602561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 883765661348328954707975678735865778209336 rfl
  have hInt18 : (5676827862463072286031649546465169987602561 : Int) * 1099511627776 < ((1440334472105 : Int)+1) * 4333533887124114067649164863028023753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3449768225775785112941189184292157974915663 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082P03LogArgument / pow2z q11EdgeS004G024082P03LogK)) = N3.frac (1440334472105) 1099511627776 := root129_rdn_cert (1440334472105 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P03LogDown = N3.frac (1440334472105) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1440334472105 : Int) * 1099511627776 = (1440334472105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082P03LogArgument / pow2z q11EdgeS004G024082P03LogK)) = q11EdgeS004G024082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P03LogUp_exact : rup (q11EdgeS004G024082P03LogArgument / pow2z q11EdgeS004G024082P03LogK) = q11EdgeS004G024082P03LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P03LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G024082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P03LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P03LogArgument = N3.frac (5676827862463072286031649546465169987602561) (2166766943562057033824582431514011876562500) := rfl
  have hInt10 : (2166766943562057033824582431514011876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4333533887124114067649164863028023753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5676827862463072286031649546465169987602561 : Int) * 1 * (4333533887124114067649164863028023753125000 : Int) = (5676827862463072286031649546465169987602561 : Int) * 2166766943562057033824582431514011876562500 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P03LogArgument / pow2z q11EdgeS004G024082P03LogK) = N3.frac (5676827862463072286031649546465169987602561) (4333533887124114067649164863028023753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4333533887124114067649164863028023753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1440334472106 : Int)-1) * 4333533887124114067649164863028023753125000 < (5676827862463072286031649546465169987602561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 883765661348328954707975678735865778209335 rfl
  have hInt18 : (5676827862463072286031649546465169987602561 : Int) * 1099511627776 ≤ (1440334472106 : Int) * 4333533887124114067649164863028023753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3449768225775785112941189184292157974915664 rfl
  have hBridge19 : (rup (q11EdgeS004G024082P03LogArgument / pow2z q11EdgeS004G024082P03LogK)) = N3.frac (1440334472106) 1099511627776 := root129_rup_cert (1440334472106 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P03LogUp = N3.frac (720167236053) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1440334472106 : Int) * 549755813888 = (720167236053 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082P03LogArgument / pow2z q11EdgeS004G024082P03LogK)) = q11EdgeS004G024082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P03LogY_exact : logCoordinate q11EdgeS004G024082P03LogDown = q11EdgeS004G024082P03LogY := by
  have hBridge1 : q11EdgeS004G024082P03LogDown = N3.frac (1440334472105) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1440334472105 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (340822844329 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082P03LogDown - (1 : Rat)) = N3.frac (340822844329) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1440334472105 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2539846099881 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082P03LogDown + (1 : Rat)) = N3.frac (2539846099881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (340822844329 : Int) * 1099511627776 * (2539846099881 : Int) = (340822844329 : Int) * 1099511627776 * (2539846099881 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082P03LogDown - (1 : Rat)) / (q11EdgeS004G024082P03LogDown + (1 : Rat))) = N3.frac (340822844329) (2539846099881) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082P03LogDown = ((q11EdgeS004G024082P03LogDown - (1 : Rat)) / (q11EdgeS004G024082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082P03LogDown = N3.frac (340822844329) (2539846099881) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt23 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (340822844329 : Int) * 2539846099881 = (340822844329 : Int) * 2539846099881 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082P03LogDown = q11EdgeS004G024082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082P03LogH0 : Rat := ((393341180507724510867650903254507825531359154369502185770687264765963800311467549600708949151671887707055462466484145875056612 : Rat) / 390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035)
def q11EdgeS004G024082P03LogH1 : Rat := ((20423661560397973266338611510698254267647872424399837045223070045693945560240322617140216567496047297 : Rat) / 60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435)
def q11EdgeS004G024082P03LogH2 : Rat := ((1903580188802440906920363489001897702884201978003895085748064098039723011872 : Rat) / 9395338989198327066333987752781776925709995361047005102684503247384710934835)
def q11EdgeS004G024082P03LogH3 : Rat := ((42204453153218036016853616831082174780166124831141 : Rat) / 291291389146875222894597124135923385623628566537447)
def q11EdgeS004G024082P03LogH4 : Rat := ((727317598210470513308060 : Rat) / 6450818211080726628214161)
def q11EdgeS004G024082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P03LogP1 : Rat := ((116160211216509767460241 : Rat) / 6450818211080726628214161)
def q11EdgeS004G024082P03LogP2 : Rat := ((13493194669864161590361536747389632559515778081 : Rat) / 41613055592410746127799589162274769374804080933921)
def q11EdgeS004G024082P03LogP3 : Rat := ((1567372342836904791942544630493510778774674077549861714965118346777521 : Rat) / 268438256834237916180971078650907912163142724601343002933842949925277455281)
def q11EdgeS004G024082P03LogP4 : Rat := ((182066302398850620690188474099306959876920259311879424196465267716592101362418305586840042561 : Rat) / 1731646395737067273364814793270503730778233022912908945799630403533532365034768163219203267568434241)
def q11EdgeS004G024082P03LogP5 : Rat := ((21148860142059427051574324816931025643471109604212117263128162482960382103709247026399453389417039633745041315317201 : Rat) / 11170536104772976309540920654416907492083993745596924211774270803468879748389118115066723584747812179839332097501392793486801)
def q11EdgeS004G024082P03LogP6 : Rat := ((2456656061090047812256427444648671126131687709237513214857924556631707101430752446062911205223784553798341063721555570748563279605070905441 : Rat) / 72059097732204279313341014272946032568111988552001196604167616443601529117918304025469054673712203166760738245927747296338843945787696589282954788961)
theorem q11EdgeS004G024082P03LogH6_exact : hsum (q11EdgeS004G024082P03LogY ^ 2) 6 0 = q11EdgeS004G024082P03LogH6 := by
  have hBridge1 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt2 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge6 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge8 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082P03LogH5_exact : hsum (q11EdgeS004G024082P03LogY ^ 2) 5 1 = q11EdgeS004G024082P03LogH5 := by
  have hBridge1 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt2 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge6 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge8 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116160211216509767460241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6450818211080726628214161 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH6)) = q11EdgeS004G024082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P03LogY ^ 2) 5 0 q11EdgeS004G024082P03LogH6 q11EdgeS004G024082P03LogH5 q11EdgeS004G024082P03LogH6_exact hBridge32
theorem q11EdgeS004G024082P03LogH4_exact : hsum (q11EdgeS004G024082P03LogY ^ 2) 4 2 = q11EdgeS004G024082P03LogH4 := by
  have hBridge1 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt2 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge6 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge8 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P03LogH4 = N3.frac (727317598210470513308060) (6450818211080726628214161) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116160211216509767460241 : Int) * (1 : Int) * (6450818211080726628214161 : Int) = (10560019201500887950931 : Int) * 6450818211080726628214161 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH5) = N3.frac (10560019201500887950931) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6450818211080726628214161 + (10560019201500887950931 : Int) * 9) * (6450818211080726628214161 : Int) = (727317598210470513308060 : Int) * 9 * 6450818211080726628214161 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH5)) = N3.frac (727317598210470513308060) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (727317598210470513308060 : Int) * 6450818211080726628214161 = (727317598210470513308060 : Int) * 6450818211080726628214161 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH5)) = q11EdgeS004G024082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P03LogY ^ 2) 4 1 q11EdgeS004G024082P03LogH5 q11EdgeS004G024082P03LogH4 q11EdgeS004G024082P03LogH5_exact hBridge32
theorem q11EdgeS004G024082P03LogH3_exact : hsum (q11EdgeS004G024082P03LogY ^ 2) 3 3 = q11EdgeS004G024082P03LogH3 := by
  have hBridge1 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt2 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge6 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge8 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P03LogH3 = N3.frac (42204453153218036016853616831082174780166124831141) (291291389146875222894597124135923385623628566537447) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P03LogH4 = N3.frac (727317598210470513308060) (6450818211080726628214161) := rfl
  have hInt19 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41613055592410746127799589162274769374804080933921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116160211216509767460241 : Int) * (727317598210470513308060 : Int) * (41613055592410746127799589162274769374804080933921 : Int) = (84485365829612841293432524115343629337434842460 : Int) * 6450818211080726628214161 * 6450818211080726628214161 := rfl
  have hBridge23 : ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH4) = N3.frac (84485365829612841293432524115343629337434842460) (41613055592410746127799589162274769374804080933921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41613055592410746127799589162274769374804080933921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (291291389146875222894597124135923385623628566537447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41613055592410746127799589162274769374804080933921 + (84485365829612841293432524115343629337434842460 : Int) * 7) * (291291389146875222894597124135923385623628566537447 : Int) = (42204453153218036016853616831082174780166124831141 : Int) * 7 * 41613055592410746127799589162274769374804080933921 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH4)) = N3.frac (42204453153218036016853616831082174780166124831141) (291291389146875222894597124135923385623628566537447) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (291291389146875222894597124135923385623628566537447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (291291389146875222894597124135923385623628566537447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42204453153218036016853616831082174780166124831141 : Int) * 291291389146875222894597124135923385623628566537447 = (42204453153218036016853616831082174780166124831141 : Int) * 291291389146875222894597124135923385623628566537447 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH4)) = q11EdgeS004G024082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P03LogY ^ 2) 3 2 q11EdgeS004G024082P03LogH4 q11EdgeS004G024082P03LogH3 q11EdgeS004G024082P03LogH4_exact hBridge32
theorem q11EdgeS004G024082P03LogH2_exact : hsum (q11EdgeS004G024082P03LogY ^ 2) 2 4 = q11EdgeS004G024082P03LogH2 := by
  have hBridge1 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt2 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge6 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge8 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P03LogH2 = N3.frac (1903580188802440906920363489001897702884201978003895085748064098039723011872) (9395338989198327066333987752781776925709995361047005102684503247384710934835) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P03LogH3 = N3.frac (42204453153218036016853616831082174780166124831141) (291291389146875222894597124135923385623628566537447) := rfl
  have hInt19 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (291291389146875222894597124135923385623628566537447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1879067797839665413266797550556355385141999072209401020536900649476942186967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116160211216509767460241 : Int) * (42204453153218036016853616831082174780166124831141 : Int) * (1879067797839665413266797550556355385141999072209401020536900649476942186967 : Int) = (4902478192555098730713187689108463548440581158898813042232689712556164981 : Int) * 6450818211080726628214161 * 291291389146875222894597124135923385623628566537447 := rfl
  have hBridge23 : ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH3) = N3.frac (4902478192555098730713187689108463548440581158898813042232689712556164981) (1879067797839665413266797550556355385141999072209401020536900649476942186967) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1879067797839665413266797550556355385141999072209401020536900649476942186967 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9395338989198327066333987752781776925709995361047005102684503247384710934835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1879067797839665413266797550556355385141999072209401020536900649476942186967 + (4902478192555098730713187689108463548440581158898813042232689712556164981 : Int) * 5) * (9395338989198327066333987752781776925709995361047005102684503247384710934835 : Int) = (1903580188802440906920363489001897702884201978003895085748064098039723011872 : Int) * 5 * 1879067797839665413266797550556355385141999072209401020536900649476942186967 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH3)) = N3.frac (1903580188802440906920363489001897702884201978003895085748064098039723011872) (9395338989198327066333987752781776925709995361047005102684503247384710934835) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9395338989198327066333987752781776925709995361047005102684503247384710934835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9395338989198327066333987752781776925709995361047005102684503247384710934835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1903580188802440906920363489001897702884201978003895085748064098039723011872 : Int) * 9395338989198327066333987752781776925709995361047005102684503247384710934835 = (1903580188802440906920363489001897702884201978003895085748064098039723011872 : Int) * 9395338989198327066333987752781776925709995361047005102684503247384710934835 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH3)) = q11EdgeS004G024082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P03LogY ^ 2) 2 3 q11EdgeS004G024082P03LogH3 q11EdgeS004G024082P03LogH2 q11EdgeS004G024082P03LogH3_exact hBridge32
theorem q11EdgeS004G024082P03LogH1_exact : hsum (q11EdgeS004G024082P03LogY ^ 2) 1 5 = q11EdgeS004G024082P03LogH1 := by
  have hBridge1 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt2 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge6 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge8 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P03LogH1 = N3.frac (20423661560397973266338611510698254267647872424399837045223070045693945560240322617140216567496047297) (60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P03LogH2 = N3.frac (1903580188802440906920363489001897702884201978003895085748064098039723011872) (9395338989198327066333987752781776925709995361047005102684503247384710934835) := rfl
  have hInt19 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9395338989198327066333987752781776925709995361047005102684503247384710934835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116160211216509767460241 : Int) * (1903580188802440906920363489001897702884201978003895085748064098039723011872 : Int) * (60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435 : Int) = (221120276798855077082438922542377408568487157082566010894048671136067968168027379582845112530981152 : Int) * 6450818211080726628214161 * 9395338989198327066333987752781776925709995361047005102684503247384710934835 := rfl
  have hBridge23 : ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH2) = N3.frac (221120276798855077082438922542377408568487157082566010894048671136067968168027379582845112530981152) (60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435 + (221120276798855077082438922542377408568487157082566010894048671136067968168027379582845112530981152 : Int) * 3) * (60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435 : Int) = (20423661560397973266338611510698254267647872424399837045223070045693945560240322617140216567496047297 : Int) * 3 * 60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH2)) = N3.frac (20423661560397973266338611510698254267647872424399837045223070045693945560240322617140216567496047297) (60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20423661560397973266338611510698254267647872424399837045223070045693945560240322617140216567496047297 : Int) * 60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435 = (20423661560397973266338611510698254267647872424399837045223070045693945560240322617140216567496047297 : Int) * 60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH2)) = q11EdgeS004G024082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P03LogY ^ 2) 1 4 q11EdgeS004G024082P03LogH2 q11EdgeS004G024082P03LogH1 q11EdgeS004G024082P03LogH2_exact hBridge32
theorem q11EdgeS004G024082P03LogH0_exact : hsum (q11EdgeS004G024082P03LogY ^ 2) 0 6 = q11EdgeS004G024082P03LogH0 := by
  have hBridge1 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt2 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge6 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge8 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P03LogH0 = N3.frac (393341180507724510867650903254507825531359154369502185770687264765963800311467549600708949151671887707055462466484145875056612) (390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P03LogH1 = N3.frac (20423661560397973266338611510698254267647872424399837045223070045693945560240322617140216567496047297) (60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435) := rfl
  have hInt19 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (116160211216509767460241 : Int) * (20423661560397973266338611510698254267647872424399837045223070045693945560240322617140216567496047297 : Int) * (390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035 : Int) = (2372416840670340033718680349916063308419373273609838358587786644553009117848415573373623685498461412678839053935398103018577 : Int) * 6450818211080726628214161 * 60607623850797354567768517764467630577238155801951813102987064123673632776216885712672114364895198435 := rfl
  have hBridge23 : ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH1) = N3.frac (2372416840670340033718680349916063308419373273609838358587786644553009117848415573373623685498461412678839053935398103018577) (390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035 + (2372416840670340033718680349916063308419373273609838358587786644553009117848415573373623685498461412678839053935398103018577 : Int) * 1) * (390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035 : Int) = (393341180507724510867650903254507825531359154369502185770687264765963800311467549600708949151671887707055462466484145875056612 : Int) * 1 * 390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH1)) = N3.frac (393341180507724510867650903254507825531359154369502185770687264765963800311467549600708949151671887707055462466484145875056612) (390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (393341180507724510867650903254507825531359154369502185770687264765963800311467549600708949151671887707055462466484145875056612 : Int) * 390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035 = (393341180507724510867650903254507825531359154369502185770687264765963800311467549600708949151671887707055462466484145875056612 : Int) * 390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P03LogY ^ 2) * q11EdgeS004G024082P03LogH1)) = q11EdgeS004G024082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P03LogY ^ 2) 0 5 q11EdgeS004G024082P03LogH1 q11EdgeS004G024082P03LogH0 q11EdgeS004G024082P03LogH1_exact hBridge32
theorem q11EdgeS004G024082P03LogP0_exact : (q11EdgeS004G024082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P03LogP0 := by
  have hBridge1 : q11EdgeS004G024082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082P03LogP1_exact : (q11EdgeS004G024082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P03LogP1 := by
  have hBridge1 : q11EdgeS004G024082P03LogP1 = N3.frac (116160211216509767460241) (6450818211080726628214161) := rfl
  have hBridge2 : q11EdgeS004G024082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt4 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge8 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge10 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (116160211216509767460241 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 1 * 6450818211080726628214161 := rfl
  have hBridge15 : (q11EdgeS004G024082P03LogP0 * (q11EdgeS004G024082P03LogY ^ 2)) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116160211216509767460241 : Int) * 6450818211080726628214161 = (116160211216509767460241 : Int) * 6450818211080726628214161 := rfl
  have hBridge19 : (q11EdgeS004G024082P03LogP0 * (q11EdgeS004G024082P03LogY ^ 2)) = q11EdgeS004G024082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P03LogY ^ 2) 0 q11EdgeS004G024082P03LogP0 q11EdgeS004G024082P03LogP1 q11EdgeS004G024082P03LogP0_exact hBridge19
theorem q11EdgeS004G024082P03LogP2_exact : (q11EdgeS004G024082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P03LogP2 := by
  have hBridge1 : q11EdgeS004G024082P03LogP2 = N3.frac (13493194669864161590361536747389632559515778081) (41613055592410746127799589162274769374804080933921) := rfl
  have hBridge2 : q11EdgeS004G024082P03LogP1 = N3.frac (116160211216509767460241) (6450818211080726628214161) := rfl
  have hBridge3 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt4 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge8 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge10 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge9.trans hBridge8
  have hInt11 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41613055592410746127799589162274769374804080933921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116160211216509767460241 : Int) * (116160211216509767460241 : Int) * (41613055592410746127799589162274769374804080933921 : Int) = (13493194669864161590361536747389632559515778081 : Int) * 6450818211080726628214161 * 6450818211080726628214161 := rfl
  have hBridge15 : (q11EdgeS004G024082P03LogP1 * (q11EdgeS004G024082P03LogY ^ 2)) = N3.frac (13493194669864161590361536747389632559515778081) (41613055592410746127799589162274769374804080933921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41613055592410746127799589162274769374804080933921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41613055592410746127799589162274769374804080933921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13493194669864161590361536747389632559515778081 : Int) * 41613055592410746127799589162274769374804080933921 = (13493194669864161590361536747389632559515778081 : Int) * 41613055592410746127799589162274769374804080933921 := rfl
  have hBridge19 : (q11EdgeS004G024082P03LogP1 * (q11EdgeS004G024082P03LogY ^ 2)) = q11EdgeS004G024082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P03LogY ^ 2) 1 q11EdgeS004G024082P03LogP1 q11EdgeS004G024082P03LogP2 q11EdgeS004G024082P03LogP1_exact hBridge19
theorem q11EdgeS004G024082P03LogP3_exact : (q11EdgeS004G024082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P03LogP3 := by
  have hBridge1 : q11EdgeS004G024082P03LogP3 = N3.frac (1567372342836904791942544630493510778774674077549861714965118346777521) (268438256834237916180971078650907912163142724601343002933842949925277455281) := rfl
  have hBridge2 : q11EdgeS004G024082P03LogP2 = N3.frac (13493194669864161590361536747389632559515778081) (41613055592410746127799589162274769374804080933921) := rfl
  have hBridge3 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt4 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge8 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge10 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge9.trans hBridge8
  have hInt11 : (41613055592410746127799589162274769374804080933921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (268438256834237916180971078650907912163142724601343002933842949925277455281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13493194669864161590361536747389632559515778081 : Int) * (116160211216509767460241 : Int) * (268438256834237916180971078650907912163142724601343002933842949925277455281 : Int) = (1567372342836904791942544630493510778774674077549861714965118346777521 : Int) * 41613055592410746127799589162274769374804080933921 * 6450818211080726628214161 := rfl
  have hBridge15 : (q11EdgeS004G024082P03LogP2 * (q11EdgeS004G024082P03LogY ^ 2)) = N3.frac (1567372342836904791942544630493510778774674077549861714965118346777521) (268438256834237916180971078650907912163142724601343002933842949925277455281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (268438256834237916180971078650907912163142724601343002933842949925277455281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (268438256834237916180971078650907912163142724601343002933842949925277455281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1567372342836904791942544630493510778774674077549861714965118346777521 : Int) * 268438256834237916180971078650907912163142724601343002933842949925277455281 = (1567372342836904791942544630493510778774674077549861714965118346777521 : Int) * 268438256834237916180971078650907912163142724601343002933842949925277455281 := rfl
  have hBridge19 : (q11EdgeS004G024082P03LogP2 * (q11EdgeS004G024082P03LogY ^ 2)) = q11EdgeS004G024082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P03LogY ^ 2) 2 q11EdgeS004G024082P03LogP2 q11EdgeS004G024082P03LogP3 q11EdgeS004G024082P03LogP2_exact hBridge19
theorem q11EdgeS004G024082P03LogP4_exact : (q11EdgeS004G024082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P03LogP4 := by
  have hBridge1 : q11EdgeS004G024082P03LogP4 = N3.frac (182066302398850620690188474099306959876920259311879424196465267716592101362418305586840042561) (1731646395737067273364814793270503730778233022912908945799630403533532365034768163219203267568434241) := rfl
  have hBridge2 : q11EdgeS004G024082P03LogP3 = N3.frac (1567372342836904791942544630493510778774674077549861714965118346777521) (268438256834237916180971078650907912163142724601343002933842949925277455281) := rfl
  have hBridge3 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt4 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge8 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge10 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge9.trans hBridge8
  have hInt11 : (268438256834237916180971078650907912163142724601343002933842949925277455281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1731646395737067273364814793270503730778233022912908945799630403533532365034768163219203267568434241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1567372342836904791942544630493510778774674077549861714965118346777521 : Int) * (116160211216509767460241 : Int) * (1731646395737067273364814793270503730778233022912908945799630403533532365034768163219203267568434241 : Int) = (182066302398850620690188474099306959876920259311879424196465267716592101362418305586840042561 : Int) * 268438256834237916180971078650907912163142724601343002933842949925277455281 * 6450818211080726628214161 := rfl
  have hBridge15 : (q11EdgeS004G024082P03LogP3 * (q11EdgeS004G024082P03LogY ^ 2)) = N3.frac (182066302398850620690188474099306959876920259311879424196465267716592101362418305586840042561) (1731646395737067273364814793270503730778233022912908945799630403533532365034768163219203267568434241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1731646395737067273364814793270503730778233022912908945799630403533532365034768163219203267568434241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1731646395737067273364814793270503730778233022912908945799630403533532365034768163219203267568434241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182066302398850620690188474099306959876920259311879424196465267716592101362418305586840042561 : Int) * 1731646395737067273364814793270503730778233022912908945799630403533532365034768163219203267568434241 = (182066302398850620690188474099306959876920259311879424196465267716592101362418305586840042561 : Int) * 1731646395737067273364814793270503730778233022912908945799630403533532365034768163219203267568434241 := rfl
  have hBridge19 : (q11EdgeS004G024082P03LogP3 * (q11EdgeS004G024082P03LogY ^ 2)) = q11EdgeS004G024082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P03LogY ^ 2) 3 q11EdgeS004G024082P03LogP3 q11EdgeS004G024082P03LogP4 q11EdgeS004G024082P03LogP3_exact hBridge19
theorem q11EdgeS004G024082P03LogP5_exact : (q11EdgeS004G024082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P03LogP5 := by
  have hBridge1 : q11EdgeS004G024082P03LogP5 = N3.frac (21148860142059427051574324816931025643471109604212117263128162482960382103709247026399453389417039633745041315317201) (11170536104772976309540920654416907492083993745596924211774270803468879748389118115066723584747812179839332097501392793486801) := rfl
  have hBridge2 : q11EdgeS004G024082P03LogP4 = N3.frac (182066302398850620690188474099306959876920259311879424196465267716592101362418305586840042561) (1731646395737067273364814793270503730778233022912908945799630403533532365034768163219203267568434241) := rfl
  have hBridge3 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt4 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge8 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge10 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge9.trans hBridge8
  have hInt11 : (1731646395737067273364814793270503730778233022912908945799630403533532365034768163219203267568434241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11170536104772976309540920654416907492083993745596924211774270803468879748389118115066723584747812179839332097501392793486801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (182066302398850620690188474099306959876920259311879424196465267716592101362418305586840042561 : Int) * (116160211216509767460241 : Int) * (11170536104772976309540920654416907492083993745596924211774270803468879748389118115066723584747812179839332097501392793486801 : Int) = (21148860142059427051574324816931025643471109604212117263128162482960382103709247026399453389417039633745041315317201 : Int) * 1731646395737067273364814793270503730778233022912908945799630403533532365034768163219203267568434241 * 6450818211080726628214161 := rfl
  have hBridge15 : (q11EdgeS004G024082P03LogP4 * (q11EdgeS004G024082P03LogY ^ 2)) = N3.frac (21148860142059427051574324816931025643471109604212117263128162482960382103709247026399453389417039633745041315317201) (11170536104772976309540920654416907492083993745596924211774270803468879748389118115066723584747812179839332097501392793486801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11170536104772976309540920654416907492083993745596924211774270803468879748389118115066723584747812179839332097501392793486801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11170536104772976309540920654416907492083993745596924211774270803468879748389118115066723584747812179839332097501392793486801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21148860142059427051574324816931025643471109604212117263128162482960382103709247026399453389417039633745041315317201 : Int) * 11170536104772976309540920654416907492083993745596924211774270803468879748389118115066723584747812179839332097501392793486801 = (21148860142059427051574324816931025643471109604212117263128162482960382103709247026399453389417039633745041315317201 : Int) * 11170536104772976309540920654416907492083993745596924211774270803468879748389118115066723584747812179839332097501392793486801 := rfl
  have hBridge19 : (q11EdgeS004G024082P03LogP4 * (q11EdgeS004G024082P03LogY ^ 2)) = q11EdgeS004G024082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P03LogY ^ 2) 4 q11EdgeS004G024082P03LogP4 q11EdgeS004G024082P03LogP5 q11EdgeS004G024082P03LogP4_exact hBridge19
theorem q11EdgeS004G024082P03LogP6_exact : (q11EdgeS004G024082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P03LogP6 := by
  have hBridge1 : q11EdgeS004G024082P03LogP6 = N3.frac (2456656061090047812256427444648671126131687709237513214857924556631707101430752446062911205223784553798341063721555570748563279605070905441) (72059097732204279313341014272946032568111988552001196604167616443601529117918304025469054673712203166760738245927747296338843945787696589282954788961) := rfl
  have hBridge2 : q11EdgeS004G024082P03LogP5 = N3.frac (21148860142059427051574324816931025643471109604212117263128162482960382103709247026399453389417039633745041315317201) (11170536104772976309540920654416907492083993745596924211774270803468879748389118115066723584747812179839332097501392793486801) := rfl
  have hBridge3 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hInt4 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge8 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge10 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge9.trans hBridge8
  have hInt11 : (11170536104772976309540920654416907492083993745596924211774270803468879748389118115066723584747812179839332097501392793486801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72059097732204279313341014272946032568111988552001196604167616443601529117918304025469054673712203166760738245927747296338843945787696589282954788961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21148860142059427051574324816931025643471109604212117263128162482960382103709247026399453389417039633745041315317201 : Int) * (116160211216509767460241 : Int) * (72059097732204279313341014272946032568111988552001196604167616443601529117918304025469054673712203166760738245927747296338843945787696589282954788961 : Int) = (2456656061090047812256427444648671126131687709237513214857924556631707101430752446062911205223784553798341063721555570748563279605070905441 : Int) * 11170536104772976309540920654416907492083993745596924211774270803468879748389118115066723584747812179839332097501392793486801 * 6450818211080726628214161 := rfl
  have hBridge15 : (q11EdgeS004G024082P03LogP5 * (q11EdgeS004G024082P03LogY ^ 2)) = N3.frac (2456656061090047812256427444648671126131687709237513214857924556631707101430752446062911205223784553798341063721555570748563279605070905441) (72059097732204279313341014272946032568111988552001196604167616443601529117918304025469054673712203166760738245927747296338843945787696589282954788961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72059097732204279313341014272946032568111988552001196604167616443601529117918304025469054673712203166760738245927747296338843945787696589282954788961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72059097732204279313341014272946032568111988552001196604167616443601529117918304025469054673712203166760738245927747296338843945787696589282954788961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2456656061090047812256427444648671126131687709237513214857924556631707101430752446062911205223784553798341063721555570748563279605070905441 : Int) * 72059097732204279313341014272946032568111988552001196604167616443601529117918304025469054673712203166760738245927747296338843945787696589282954788961 = (2456656061090047812256427444648671126131687709237513214857924556631707101430752446062911205223784553798341063721555570748563279605070905441 : Int) * 72059097732204279313341014272946032568111988552001196604167616443601529117918304025469054673712203166760738245927747296338843945787696589282954788961 := rfl
  have hBridge19 : (q11EdgeS004G024082P03LogP5 * (q11EdgeS004G024082P03LogY ^ 2)) = q11EdgeS004G024082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P03LogY ^ 2) 5 q11EdgeS004G024082P03LogP5 q11EdgeS004G024082P03LogP6 q11EdgeS004G024082P03LogP5_exact hBridge19
def q11EdgeS004G024082P03LogPositive : QI := ⟨((529500848721 : Rat) / 549755813888), ((132375212183 : Rat) / 137438953472)⟩
theorem q11EdgeS004G024082P03LogPositive_exact : logPos q11EdgeS004G024082P03LogArgument q11EdgeS004G024082P03LogK = q11EdgeS004G024082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082P03LogArgument q11EdgeS004G024082P03LogK q11EdgeS004G024082P03LogDown q11EdgeS004G024082P03LogUp q11EdgeS004G024082P03LogY q11EdgeS004G024082P03LogH0 q11EdgeS004G024082P03LogP6 q11EdgeS004G024082P03LogPositive
    q11EdgeS004G024082P03LogDown_exact q11EdgeS004G024082P03LogUp_exact q11EdgeS004G024082P03LogY_exact q11EdgeS004G024082P03LogH0_exact q11EdgeS004G024082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P03LogDown = N3.frac (1440334472105) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082P03LogUp = N3.frac (720167236053) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G024082P03LogY = N3.frac (340822844329) (2539846099881) := rfl
  have hBridge7 : q11EdgeS004G024082P03LogH0 = N3.frac (393341180507724510867650903254507825531359154369502185770687264765963800311467549600708949151671887707055462466484145875056612) (390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035) := rfl
  have hBridge8 : q11EdgeS004G024082P03LogP6 = N3.frac (2456656061090047812256427444648671126131687709237513214857924556631707101430752446062911205223784553798341063721555570748563279605070905441) (72059097732204279313341014272946032568111988552001196604167616443601529117918304025469054673712203166760738245927747296338843945787696589282954788961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1440334472105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1440334472104 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2539846099881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2539846099880 rfl
  have hInt15 : (0 : Int) * 2539846099881 ≤ (340822844329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 340822844329 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G024082P03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340822844329 : Int) * (393341180507724510867650903254507825531359154369502185770687264765963800311467549600708949151671887707055462466484145875056612 : Int) * (993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835 : Int) = (134059659932369280149463052521827360088586712777465923606148184530672886931204546371097512284757444394067332639183628429520947155738153348 : Int) * 2539846099881 * 390968763667054170833932222904591762222939781095892347412099478121410791193619134027335325466173426294376623412548747772038035 := rfl
  have hBridge21 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogH0) = N3.frac (134059659932369280149463052521827360088586712777465923606148184530672886931204546371097512284757444394067332639183628429520947155738153348) (993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (134059659932369280149463052521827360088586712777465923606148184530672886931204546371097512284757444394067332639183628429520947155738153348 : Int) * (993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835 : Int) = (268119319864738560298926105043654720177173425554931847212296369061345773862409092742195024569514888788134665278367256859041894311476306696 : Int) * 1 * 993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogH0)) = N3.frac (268119319864738560298926105043654720177173425554931847212296369061345773862409092742195024569514888788134665278367256859041894311476306696) (993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (72059097732204279313341014272946032568111988552001196604167616443601529117918304025469054673712203166760738245927747296338843945787696589282954788961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (183019018336082850587167543832898735630111640611439559752740221974681267327392662632669601004683894229333158490195902001126355145953170180724878623094247282213641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340822844329 : Int) * (2456656061090047812256427444648671126131687709237513214857924556631707101430752446062911205223784553798341063721555570748563279605070905441 : Int) * (183019018336082850587167543832898735630111640611439559752740221974681267327392662632669601004683894229333158490195902001126355145953170180724878623094247282213641 : Int) = (837284506278787679567839389197177303318297324079499581714602751016914654016457154097835554638535694587446722019220003690960328645244781804125022094089 : Int) * 2539846099881 * 72059097732204279313341014272946032568111988552001196604167616443601529117918304025469054673712203166760738245927747296338843945787696589282954788961 := rfl
  have hBridge31 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogP6) = N3.frac (837284506278787679567839389197177303318297324079499581714602751016914654016457154097835554638535694587446722019220003690960328645244781804125022094089) (183019018336082850587167543832898735630111640611439559752740221974681267327392662632669601004683894229333158490195902001126355145953170180724878623094247282213641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2539846099881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (340822844329 : Int) * (340822844329 : Int) * (6450818211080726628214161 : Int) = (116160211216509767460241 : Int) * 2539846099881 * 2539846099881 := rfl
  have hBridge36 : (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) = N3.frac (116160211216509767460241) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G024082P03LogY ^ 2) = (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogY) := pow_two q11EdgeS004G024082P03LogY
  have hBridge38 : (q11EdgeS004G024082P03LogY ^ 2) = N3.frac (116160211216509767460241) (6450818211080726628214161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6450818211080726628214161 - (116160211216509767460241 : Int) * 1) * (6450818211080726628214161 : Int) = (6334657999864216860753920 : Int) * 1 * 6450818211080726628214161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G024082P03LogY ^ 2)) = N3.frac (6334657999864216860753920) (6450818211080726628214161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (183019018336082850587167543832898735630111640611439559752740221974681267327392662632669601004683894229333158490195902001126355145953170180724878623094247282213641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6450818211080726628214161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (179723385575878935329467787395503766518398390170393067400798896640446273510845178905087207638093471392354315880976694991992447594887402142748855012855052259819520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6334657999864216860753920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (837284506278787679567839389197177303318297324079499581714602751016914654016457154097835554638535694587446722019220003690960328645244781804125022094089 : Int) * 6450818211080726628214161 * (179723385575878935329467787395503766518398390170393067400798896640446273510845178905087207638093471392354315880976694991992447594887402142748855012855052259819520 : Int) = (837284506278787679567839389197177303318297324079499581714602751016914654016457154097835554638535694587446722019220003690960328645244781804125022094089 : Int) * 183019018336082850587167543832898735630111640611439559752740221974681267327392662632669601004683894229333158490195902001126355145953170180724878623094247282213641 * (6334657999864216860753920 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogP6) / ((1 : Rat) - (q11EdgeS004G024082P03LogY ^ 2))) = N3.frac (837284506278787679567839389197177303318297324079499581714602751016914654016457154097835554638535694587446722019220003690960328645244781804125022094089) (179723385575878935329467787395503766518398390170393067400798896640446273510845178905087207638093471392354315880976694991992447594887402142748855012855052259819520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (179723385575878935329467787395503766518398390170393067400798896640446273510845178905087207638093471392354315880976694991992447594887402142748855012855052259819520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (89861692787939467664733893697751883259199195085196533700399448320223136755422589452543603819046735696177157940488347495996223797443701071374427506427526129909760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (837284506278787679567839389197177303318297324079499581714602751016914654016457154097835554638535694587446722019220003690960328645244781804125022094089 : Int) * (89861692787939467664733893697751883259199195085196533700399448320223136755422589452543603819046735696177157940488347495996223797443701071374427506427526129909760 : Int) = (837284506278787679567839389197177303318297324079499581714602751016914654016457154097835554638535694587446722019220003690960328645244781804125022094089 : Int) * 1 * 179723385575878935329467787395503766518398390170393067400798896640446273510845178905087207638093471392354315880976694991992447594887402142748855012855052259819520 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogP6) / ((1 : Rat) - (q11EdgeS004G024082P03LogY ^ 2)))) = N3.frac (837284506278787679567839389197177303318297324079499581714602751016914654016457154097835554638535694587446722019220003690960328645244781804125022094089) (89861692787939467664733893697751883259199195085196533700399448320223136755422589452543603819046735696177157940488347495996223797443701071374427506427526129909760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G024082P03LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G024082P03LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G024082P03LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G024082P03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((720167236053 : Int) * 1099511627776 - (1440334472105 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G024082P03LogUp - q11EdgeS004G024082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1440334472105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1440334472105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1440334472105 : Int) = (1 : Int) * 1099511627776 * (1440334472105 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G024082P03LogUp - q11EdgeS004G024082P03LogDown) / q11EdgeS004G024082P03LogDown) = N3.frac (1) (1440334472105) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (89861692787939467664733893697751883259199195085196533700399448320223136755422589452543603819046735696177157940488347495996223797443701071374427506427526129909760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (209677283171858757884379085294754394271464788532125245300932046080520652429319375389268408911109049957746701861139477490657855527368635833206997514997560969789440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((268119319864738560298926105043654720177173425554931847212296369061345773862409092742195024569514888788134665278367256859041894311476306696 : Int) * 89861692787939467664733893697751883259199195085196533700399448320223136755422589452543603819046735696177157940488347495996223797443701071374427506427526129909760 - (837284506278787679567839389197177303318297324079499581714602751016914654016457154097835554638535694587446722019220003690960328645244781804125022094089 : Int) * 993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835) * (209677283171858757884379085294754394271464788532125245300932046080520652429319375389268408911109049957746701861139477490657855527368635833206997514997560969789440 : Int) = (56614806481356968017426714859661171179135324682656895176738520740642422508035424319763254013862885660931328563628501513988133817138001716903710242474452005255403 : Int) * 993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835 * 89861692787939467664733893697751883259199195085196533700399448320223136755422589452543603819046735696177157940488347495996223797443701071374427506427526129909760 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogP6) / ((1 : Rat) - (q11EdgeS004G024082P03LogY ^ 2))))) = N3.frac (56614806481356968017426714859661171179135324682656895176738520740642422508035424319763254013862885660931328563628501513988133817138001716903710242474452005255403) (209677283171858757884379085294754394271464788532125245300932046080520652429319375389268408911109049957746701861139477490657855527368635833206997514997560969789440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G024082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (209677283171858757884379085294754394271464788532125245300932046080520652429319375389268408911109049957746701861139477490657855527368635833206997514997560969789440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (19996383969484210766256245164370955874582747319424175767987446411182465784961640871931877986060051914000196634401271580758843949066985686608028174876934144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((56614806481356968017426714859661171179135324682656895176738520740642422508035424319763254013862885660931328563628501513988133817138001716903710242474452005255403 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 209677283171858757884379085294754394271464788532125245300932046080520652429319375389268408911109049957746701861139477490657855527368635833206997514997560969789440) * (19996383969484210766256245164370955874582747319424175767987446411182465784961640871931877986060051914000196634401271580758843949066985686608028174876934144000000000000000000000 : Int) = (19259645856800091992060587239579161032419584395442162673218647344361570882055886984938621930002409778653794397372958152108964654205427561310978453608351223496234694004847580923 : Int) * 209677283171858757884379085294754394271464788532125245300932046080520652429319375389268408911109049957746701861139477490657855527368635833206997514997560969789440 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogP6) / ((1 : Rat) - (q11EdgeS004G024082P03LogY ^ 2))))) + ((q11EdgeS004G024082P03LogK : Rat) * L2.lo)) = N3.frac (19259645856800091992060587239579161032419584395442162673218647344361570882055886984938621930002409778653794397372958152108964654205427561310978453608351223496234694004847580923) (19996383969484210766256245164370955874582747319424175767987446411182465784961640871931877986060051914000196634401271580758843949066985686608028174876934144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (89861692787939467664733893697751883259199195085196533700399448320223136755422589452543603819046735696177157940488347495996223797443701071374427506427526129909760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (125806369903115254730627451176852636562878873119275147180559227648312391457591625233561045346665429974648021116683686494394713316421181499924198508998536581873664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((268119319864738560298926105043654720177173425554931847212296369061345773862409092742195024569514888788134665278367256859041894311476306696 : Int) * 89861692787939467664733893697751883259199195085196533700399448320223136755422589452543603819046735696177157940488347495996223797443701071374427506427526129909760 + (837284506278787679567839389197177303318297324079499581714602751016914654016457154097835554638535694587446722019220003690960328645244781804125022094089 : Int) * 993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835) * (125806369903115254730627451176852636562878873119275147180559227648312391457591625233561045346665429974648021116683686494394713316421181499924198508998536581873664 : Int) = (33968883891158577428036634418586652997233291258885369613465711273186341207668615623104032439791670949546697083021951730046696300617489950348911534536221265016691 : Int) * 993000489575063951404917057679320124848414513846726070644054762976660686614580018292664242828238354966935281176499809902601191261540973835 * 89861692787939467664733893697751883259199195085196533700399448320223136755422589452543603819046735696177157940488347495996223797443701071374427506427526129909760 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogP6) / ((1 : Rat) - (q11EdgeS004G024082P03LogY ^ 2))))) = N3.frac (33968883891158577428036634418586652997233291258885369613465711273186341207668615623104032439791670949546697083021951730046696300617489950348911534536221265016691) (125806369903115254730627451176852636562878873119275147180559227648312391457591625233561045346665429974648021116683686494394713316421181499924198508998536581873664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (125806369903115254730627451176852636562878873119275147180559227648312391457591625233561045346665429974648021116683686494394713316421181499924198508998536581873664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1440334472105 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (629031849515576273653137255884263182814394365596375735902796138241561957287958126167805226733327149873240105583418432471973566582105907499620992544992682909368320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((33968883891158577428036634418586652997233291258885369613465711273186341207668615623104032439791670949546697083021951730046696300617489950348911534536221265016691 : Int) * 1440334472105 + (1 : Int) * 125806369903115254730627451176852636562878873119275147180559227648312391457591625233561045346665429974648021116683686494394713316421181499924198508998536581873664) * (629031849515576273653137255884263182814394365596375735902796138241561957287958126167805226733327149873240105583418432471973566582105907499620992544992682909368320 : Int) = (169844419456229613374053189486432672552638159395020878382277515355252594446798019735774731275217383194930248170169043252499248526425115191672771121916082755179839 : Int) * 125806369903115254730627451176852636562878873119275147180559227648312391457591625233561045346665429974648021116683686494394713316421181499924198508998536581873664 * 1440334472105 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogP6) / ((1 : Rat) - (q11EdgeS004G024082P03LogY ^ 2))))) + ((q11EdgeS004G024082P03LogUp - q11EdgeS004G024082P03LogDown) / q11EdgeS004G024082P03LogDown)) = N3.frac (169844419456229613374053189486432672552638159395020878382277515355252594446798019735774731275217383194930248170169043252499248526425115191672771121916082755179839) (629031849515576273653137255884263182814394365596375735902796138241561957287958126167805226733327149873240105583418432471973566582105907499620992544992682909368320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G024082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (629031849515576273653137255884263182814394365596375735902796138241561957287958126167805226733327149873240105583418432471973566582105907499620992544992682909368320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (59989151908452632298768735493112867623748241958272527303962339233547397354884922615795633958180155742000589903203814742276531847200957059824084524630802432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((169844419456229613374053189486432672552638159395020878382277515355252594446798019735774731275217383194930248170169043252499248526425115191672771121916082755179839 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 629031849515576273653137255884263182814394365596375735902796138241561957287958126167805226733327149873240105583418432471973566582105907499620992544992682909368320) * (59989151908452632298768735493112867623748241958272527303962339233547397354884922615795633958180155742000589903203814742276531847200957059824084524630802432000000000000000000000 : Int) = (57778937571559820856324171687777851681785322801016739945589431594062810815360408348874716191973008100524377930317809570272672540477546767169020676631903402593315573460560263951 : Int) * 629031849515576273653137255884263182814394365596375735902796138241561957287958126167805226733327149873240105583418432471973566582105907499620992544992682909368320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogP6) / ((1 : Rat) - (q11EdgeS004G024082P03LogY ^ 2))))) + ((q11EdgeS004G024082P03LogUp - q11EdgeS004G024082P03LogDown) / q11EdgeS004G024082P03LogDown)) + ((q11EdgeS004G024082P03LogK : Rat) * L2.hi)) = N3.frac (57778937571559820856324171687777851681785322801016739945589431594062810815360408348874716191973008100524377930317809570272672540477546767169020676631903402593315573460560263951) (59989151908452632298768735493112867623748241958272527303962339233547397354884922615795633958180155742000589903203814742276531847200957059824084524630802432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (19996383969484210766256245164370955874582747319424175767987446411182465784961640871931877986060051914000196634401271580758843949066985686608028174876934144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1059001697442 : Int) * 19996383969484210766256245164370955874582747319424175767987446411182465784961640871931877986060051914000196634401271580758843949066985686608028174876934144000000000000000000000 ≤ (19259645856800091992060587239579161032419584395442162673218647344361570882055886984938621930002409778653794397372958152108964654205427561310978453608351223496234694004847580923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13786214134023619601991268616874871696043639781952789166648059368207767979893272678772916657364095661648100602806405751930187550868275566947076585018926564195232135423614517248 rfl
  have hInt114 : (19259645856800091992060587239579161032419584395442162673218647344361570882055886984938621930002409778653794397372958152108964654205427561310978453608351223496234694004847580923 : Int) * 1099511627776 < ((1059001697442 : Int)+1) * 19996383969484210766256245164370955874582747319424175767987446411182465784961640871931877986060051914000196634401271580758843949066985686608028174876934144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6210169835460591164264976547496084178539107537471386601339387042974697805068368193158961328695956252352096031594865828828656398198710119660951589858007579804767864576385482751 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogP6) / ((1 : Rat) - (q11EdgeS004G024082P03LogY ^ 2))))) + ((q11EdgeS004G024082P03LogK : Rat) * L2.lo))) = N3.frac (1059001697442) 1099511627776 := root129_rdn_cert (1059001697442 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (59989151908452632298768735493112867623748241958272527303962339233547397354884922615795633958180155742000589903203814742276531847200957059824084524630802432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1059001697464 : Int)-1) * 59989151908452632298768735493112867623748241958272527303962339233547397354884922615795633958180155742000589903203814742276531847200957059824084524630802432000000000000000000000 < (57778937571559820856324171687777851681785322801016739945589431594062810815360408348874716191973008100524377930317809570272672540477546767169020676631903402593315573460560263951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56519530969273584282935787523075998358877855344785389619667382893971102622325160109275756522461626293366027485466150015892222717297247729335826494780835896471521153708223102975 rfl
  have hInt118 : (57778937571559820856324171687777851681785322801016739945589431594062810815360408348874716191973008100524377930317809570272672540477546767169020676631903402593315573460560263951 : Int) * 1099511627776 ≤ (1059001697464 : Int) * 59989151908452632298768735493112867623748241958272527303962339233547397354884922615795633958180155742000589903203814742276531847200957059824084524630802432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3469620939179048015832947970036869264870386613487137684294956339576294732559762506519877435718529448634562417737664726384309129903709330488258029849966535528478846291776897024 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogP6) / ((1 : Rat) - (q11EdgeS004G024082P03LogY ^ 2))))) + ((q11EdgeS004G024082P03LogUp - q11EdgeS004G024082P03LogDown) / q11EdgeS004G024082P03LogDown)) + ((q11EdgeS004G024082P03LogK : Rat) * L2.hi))) = N3.frac (1059001697464) 1099511627776 := root129_rup_cert (1059001697464 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G024082P03LogPositive.lo = N3.frac (529500848721) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G024082P03LogPositive.hi = N3.frac (132375212183) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1059001697442 : Int) * 549755813888 = (529500848721 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogH0)) - ((2 : Rat) * ((q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogP6) / ((1 : Rat) - (q11EdgeS004G024082P03LogY ^ 2))))) + ((q11EdgeS004G024082P03LogK : Rat) * L2.lo))) = q11EdgeS004G024082P03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1059001697464 : Int) * 137438953472 = (132375212183 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogH0)) + ((2 : Rat) * ((q11EdgeS004G024082P03LogY * q11EdgeS004G024082P03LogP6) / ((1 : Rat) - (q11EdgeS004G024082P03LogY ^ 2))))) + ((q11EdgeS004G024082P03LogUp - q11EdgeS004G024082P03LogDown) / q11EdgeS004G024082P03LogDown)) + ((q11EdgeS004G024082P03LogK : Rat) * L2.hi))) = q11EdgeS004G024082P03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G024082P03LogValue : QI := ⟨((529500848721 : Rat) / 549755813888), ((132375212183 : Rat) / 137438953472)⟩
theorem q11EdgeS004G024082P03LogValue_exact : logI q11EdgeS004G024082P03LogArgument = q11EdgeS004G024082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082P03LogArgument q11EdgeS004G024082P03LogK q11EdgeS004G024082P03LogPositive q11EdgeS004G024082P03LogValue q11EdgeS004G024082P03LogK_exact q11EdgeS004G024082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P03LogArgument = N3.frac (5676827862463072286031649546465169987602561) (2166766943562057033824582431514011876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2166766943562057033824582431514011876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2166766943562057033824582431514011876562499 rfl
  have hInt7 : (0 : Int) * 2166766943562057033824582431514011876562500 < (5676827862463072286031649546465169987602561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5676827862463072286031649546465169987602560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P03LogPositive.lo = N3.frac (529500848721) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G024082P03LogPositive.hi = N3.frac (132375212183) (137438953472) := rfl
  have hBridge11 : q11EdgeS004G024082P03LogValue.lo = N3.frac (529500848721) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G024082P03LogValue.hi = N3.frac (132375212183) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (529500848721 : Int) * 549755813888 = (529500848721 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G024082P03LogPositive.lo = q11EdgeS004G024082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (132375212183 : Int) * 137438953472 = (132375212183 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS004G024082P03LogPositive.hi = q11EdgeS004G024082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082P03AtanMagnitude : Rat := ((2054660091228503376831 : Rat) / 1206316613487500000000)
def q11EdgeS004G024082P03AtanReduced : Rat := ((1206316613487500000000 : Rat) / 2054660091228503376831)
def q11EdgeS004G024082P03AtanRatio : Rat := ((357973135746496623169 : Rat) / 5315636795944506753662)
def q11EdgeS004G024082P03AtanDown : Rat := ((74044868055 : Rat) / 1099511627776)
def q11EdgeS004G024082P03AtanUp : Rat := ((9255608507 : Rat) / 137438953472)
def q11EdgeS004G024082P03AtanIndex : Nat := 2
theorem q11EdgeS004G024082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082P03AtanArgument = q11EdgeS004G024082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082P03AtanArgument = N3.frac (2054660091228503376831) (1206316613487500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1206316613487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1206316613487499999999 rfl
  have hInt5 : (0 : Int) * 1206316613487500000000 ≤ (2054660091228503376831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2054660091228503376831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082P03AtanMagnitude = N3.frac (2054660091228503376831) (1206316613487500000000) := rfl
  have hInt8 : (1206316613487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1206316613487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2054660091228503376831 : Int) * 1206316613487500000000 = (2054660091228503376831 : Int) * 1206316613487500000000 := rfl
  have hBridge11 : q11EdgeS004G024082P03AtanArgument = q11EdgeS004G024082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082P03AtanMagnitude = q11EdgeS004G024082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G024082P03AtanMagnitude = N3.frac (2054660091228503376831) (1206316613487500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1206316613487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1206316613487499999999 rfl
  have hInt5 : (1 : Int) * 1206316613487500000000 < (2054660091228503376831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 848343477741003376830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1206316613487500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2054660091228503376831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2054660091228503376831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1206316613487500000000 * (2054660091228503376831 : Int) = (1206316613487500000000 : Int) * 1 * (2054660091228503376831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082P03AtanMagnitude) = N3.frac (1206316613487500000000) (2054660091228503376831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082P03AtanReduced = N3.frac (1206316613487500000000) (2054660091228503376831) := rfl
  have hInt14 : (2054660091228503376831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2054660091228503376831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1206316613487500000000 : Int) * 2054660091228503376831 = (1206316613487500000000 : Int) * 2054660091228503376831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082P03AtanMagnitude) = q11EdgeS004G024082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082P03AtanIndex_exact : atIdx q11EdgeS004G024082P03AtanReduced = q11EdgeS004G024082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G024082P03AtanReduced = N3.frac (1206316613487500000000) (2054660091228503376831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2054660091228503376831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2054660091228503376830 rfl
  have hInt12 : (1 : Int) * 2054660091228503376831 ≤ (1206316613487500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7595872816671496623169 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (2054660091228503376831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2054660091228503376830 rfl
  have hInt24 : (3 : Int) * 2054660091228503376831 ≤ (1206316613487500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3486552634214489869507 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (2054660091228503376831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2054660091228503376830 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (1206316613487500000000 : Int) * 8 < (5 : Int) * 2054660091228503376831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 622767548242516884154 rfl
  have hBridge37 : q11EdgeS004G024082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G024082P03AtanIndex]
theorem q11EdgeS004G024082P03AtanRatio_exact : (q11EdgeS004G024082P03AtanReduced - (q11EdgeS004G024082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082P03AtanReduced * ((q11EdgeS004G024082P03AtanIndex : Rat) / 4)) = q11EdgeS004G024082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G024082P03AtanReduced = N3.frac (1206316613487500000000) (2054660091228503376831) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G024082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G024082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G024082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2054660091228503376831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4109320182457006753662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1206316613487500000000 : Int) * 2 - (1 : Int) * 2054660091228503376831) * (4109320182457006753662 : Int) = (357973135746496623169 : Int) * 2054660091228503376831 * 2 := rfl
  have hBridge16 : (q11EdgeS004G024082P03AtanReduced - ((q11EdgeS004G024082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (357973135746496623169) (4109320182457006753662) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2054660091228503376831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2054660091228503376831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1206316613487500000000 : Int) * (1 : Int) * (2054660091228503376831 : Int) = (603158306743750000000 : Int) * 2054660091228503376831 * 2 := rfl
  have hBridge22 : (q11EdgeS004G024082P03AtanReduced * ((q11EdgeS004G024082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (603158306743750000000) (2054660091228503376831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2054660091228503376831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2054660091228503376831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2054660091228503376831 + (603158306743750000000 : Int) * 1) * (2054660091228503376831 : Int) = (2657818397972253376831 : Int) * 1 * 2054660091228503376831 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082P03AtanReduced * ((q11EdgeS004G024082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2657818397972253376831) (2054660091228503376831) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4109320182457006753662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2054660091228503376831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5315636795944506753662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2657818397972253376831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (357973135746496623169 : Int) * 2054660091228503376831 * (5315636795944506753662 : Int) = (357973135746496623169 : Int) * 4109320182457006753662 * (2657818397972253376831 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082P03AtanReduced - ((q11EdgeS004G024082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P03AtanReduced * ((q11EdgeS004G024082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (357973135746496623169) (5315636795944506753662) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082P03AtanRatio = N3.frac (357973135746496623169) (5315636795944506753662) := rfl
  have hInt35 : (5315636795944506753662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5315636795944506753662 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (357973135746496623169 : Int) * 5315636795944506753662 = (357973135746496623169 : Int) * 5315636795944506753662 := rfl
  have hBridge38 : ((q11EdgeS004G024082P03AtanReduced - ((q11EdgeS004G024082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P03AtanReduced * ((q11EdgeS004G024082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082P03AtanDown_exact : rdn q11EdgeS004G024082P03AtanRatio = q11EdgeS004G024082P03AtanDown := by
  have hBridge1 : q11EdgeS004G024082P03AtanRatio = N3.frac (357973135746496623169) (5315636795944506753662) := rfl
  have hInt2 : 0 < (5315636795944506753662 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74044868055 : Int) * 5315636795944506753662 ≤ (357973135746496623169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 695553352875287474734 rfl
  have hInt4 : (357973135746496623169 : Int) * 1099511627776 < ((74044868055 : Int)+1) * 5315636795944506753662 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4620083443069219278927 rfl
  have hBridge5 : (rdn q11EdgeS004G024082P03AtanRatio) = N3.frac (74044868055) 1099511627776 := root129_rdn_cert (74044868055 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74044868055 : Int) * 1099511627776 = (74044868055 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082P03AtanRatio) = q11EdgeS004G024082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082P03AtanUp_exact : rup q11EdgeS004G024082P03AtanRatio = q11EdgeS004G024082P03AtanUp := by
  have hBridge1 : q11EdgeS004G024082P03AtanRatio = N3.frac (357973135746496623169) (5315636795944506753662) := rfl
  have hInt2 : 0 < (5315636795944506753662 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74044868056 : Int)-1) * 5315636795944506753662 < (357973135746496623169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 695553352875287474733 rfl
  have hInt4 : (357973135746496623169 : Int) * 1099511627776 ≤ (74044868056 : Int) * 5315636795944506753662 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4620083443069219278928 rfl
  have hBridge5 : (rup q11EdgeS004G024082P03AtanRatio) = N3.frac (74044868056) 1099511627776 := root129_rup_cert (74044868056 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P03AtanUp = N3.frac (9255608507) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74044868056 : Int) * 137438953472 = (9255608507 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082P03AtanRatio) = q11EdgeS004G024082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082P03AtanH0 : Rat := ((198533477303954260676427548095618382935845191485031821570912249111189711493431436932869275239671167611665611512175497467977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G024082P03AtanH1 : Rat := ((164024907446940376810789421449263249442738535791173966879462264750341963621781354087333190197728597 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G024082P03AtanH2 : Rat := ((135608063741525482051684698529720265289624465718215887169349959913556668877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G024082P03AtanH3 : Rat := ((16020021279483238148678486982190718231215892359911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G024082P03AtanH4 : Rat := ((13248840233393379686420711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G024082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P03AtanP1 : Rat := ((5482642485282359483025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G024082P03AtanP2 : Rat := ((30059368621423127420430729511904145263150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G024082P03AtanP3 : Rat := ((164804771484577867340824915819720502675165986619160838057705640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G024082P03AtanP4 : Rat := ((903565641918597327849939326802460583500316617900505723271232148708066462929501437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G024082P03AtanP5 : Rat := ((4953927376624328948808838468424324900730285196907913426546713813713601873224931711367843761226916021494140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G024082P03AtanP6 : Rat := ((27160612704083930152361767922108740027682294312038754558246668755853755675971393342303560975707638384999952116733628459941650390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G024082P03AtanH6_exact : hsum (-q11EdgeS004G024082P03AtanDown ^ 2) 6 0 = q11EdgeS004G024082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74044868055 : Int) * (74044868055 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03AtanDown ^ 2) = (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) := pow_two q11EdgeS004G024082P03AtanDown
  have hBridge8 : (q11EdgeS004G024082P03AtanDown ^ 2) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P03AtanDown ^ 2)) = N3.frac (-5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082P03AtanH5_exact : hsum (-q11EdgeS004G024082P03AtanDown ^ 2) 5 1 = q11EdgeS004G024082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74044868055 : Int) * (74044868055 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03AtanDown ^ 2) = (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) := pow_two q11EdgeS004G024082P03AtanDown
  have hBridge8 : (q11EdgeS004G024082P03AtanDown ^ 2) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P03AtanDown ^ 2)) = N3.frac (-5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5482642485282359483025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH6)) = q11EdgeS004G024082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P03AtanDown ^ 2) 5 0 q11EdgeS004G024082P03AtanH6 q11EdgeS004G024082P03AtanH5 q11EdgeS004G024082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2155662bcd9cb107 : q11EdgeS004G024082P03AtanH4 = N3.frac (13248840233393379686420711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanH4_exact : hsum (-q11EdgeS004G024082P03AtanDown ^ 2) 4 2 = q11EdgeS004G024082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74044868055 : Int) * (74044868055 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03AtanDown ^ 2) = (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) := pow_two q11EdgeS004G024082P03AtanDown
  have hBridge8 : (q11EdgeS004G024082P03AtanDown ^ 2) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P03AtanDown ^ 2)) = N3.frac (-5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P03AtanH4 = N3.frac (13248840233393379686420711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2155662bcd9cb107
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5482642485282359483025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5482642485282359483025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH5) = N3.frac (-5482642485282359483025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5482642485282359483025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13248840233393379686420711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH5)) = N3.frac (13248840233393379686420711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13248840233393379686420711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13248840233393379686420711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH5)) = q11EdgeS004G024082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P03AtanDown ^ 2) 4 1 q11EdgeS004G024082P03AtanH5 q11EdgeS004G024082P03AtanH4 q11EdgeS004G024082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_214a6011bfb85ade : q11EdgeS004G024082P03AtanH3 = N3.frac (16020021279483238148678486982190718231215892359911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanH3_exact : hsum (-q11EdgeS004G024082P03AtanDown ^ 2) 3 3 = q11EdgeS004G024082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74044868055 : Int) * (74044868055 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03AtanDown ^ 2) = (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) := pow_two q11EdgeS004G024082P03AtanDown
  have hBridge8 : (q11EdgeS004G024082P03AtanDown ^ 2) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P03AtanDown ^ 2)) = N3.frac (-5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P03AtanH3 = N3.frac (16020021279483238148678486982190718231215892359911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_214a6011bfb85ade
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P03AtanH4 = N3.frac (13248840233393379686420711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2155662bcd9cb107
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5482642485282359483025 : Int) * (13248840233393379686420711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8070961593813421651720882526913569285623658975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH4) = N3.frac (-8070961593813421651720882526913569285623658975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8070961593813421651720882526913569285623658975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16020021279483238148678486982190718231215892359911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH4)) = N3.frac (16020021279483238148678486982190718231215892359911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16020021279483238148678486982190718231215892359911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16020021279483238148678486982190718231215892359911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH4)) = q11EdgeS004G024082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P03AtanDown ^ 2) 3 2 q11EdgeS004G024082P03AtanH4 q11EdgeS004G024082P03AtanH3 q11EdgeS004G024082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0277c1c4dc1bfbf1 : q11EdgeS004G024082P03AtanH2 = N3.frac (135608063741525482051684698529720265289624465718215887169349959913556668877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanH2_exact : hsum (-q11EdgeS004G024082P03AtanDown ^ 2) 2 4 = q11EdgeS004G024082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74044868055 : Int) * (74044868055 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03AtanDown ^ 2) = (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) := pow_two q11EdgeS004G024082P03AtanDown
  have hBridge8 : (q11EdgeS004G024082P03AtanDown ^ 2) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P03AtanDown ^ 2)) = N3.frac (-5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P03AtanH2 = N3.frac (135608063741525482051684698529720265289624465718215887169349959913556668877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0277c1c4dc1bfbf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P03AtanH3 = N3.frac (16020021279483238148678486982190718231215892359911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_214a6011bfb85ade
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5482642485282359483025 : Int) * (16020021279483238148678486982190718231215892359911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-87832049282022265245841805496892085818358868241354521202743517195010775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH3) = N3.frac (-87832049282022265245841805496892085818358868241354521202743517195010775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-87832049282022265245841805496892085818358868241354521202743517195010775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135608063741525482051684698529720265289624465718215887169349959913556668877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH3)) = N3.frac (135608063741525482051684698529720265289624465718215887169349959913556668877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135608063741525482051684698529720265289624465718215887169349959913556668877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135608063741525482051684698529720265289624465718215887169349959913556668877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH3)) = q11EdgeS004G024082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P03AtanDown ^ 2) 2 3 q11EdgeS004G024082P03AtanH3 q11EdgeS004G024082P03AtanH2 q11EdgeS004G024082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_08ee1b1f306888c8 : q11EdgeS004G024082P03AtanH1 = N3.frac (164024907446940376810789421449263249442738535791173966879462264750341963621781354087333190197728597) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanH1_exact : hsum (-q11EdgeS004G024082P03AtanDown ^ 2) 1 5 = q11EdgeS004G024082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74044868055 : Int) * (74044868055 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03AtanDown ^ 2) = (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) := pow_two q11EdgeS004G024082P03AtanDown
  have hBridge8 : (q11EdgeS004G024082P03AtanDown ^ 2) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P03AtanDown ^ 2)) = N3.frac (-5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P03AtanH1 = N3.frac (164024907446940376810789421449263249442738535791173966879462264750341963621781354087333190197728597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08ee1b1f306888c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P03AtanH2 = N3.frac (135608063741525482051684698529720265289624465718215887169349959913556668877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0277c1c4dc1bfbf1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5482642485282359483025 : Int) * (135608063741525482051684698529720265289624465718215887169349959913556668877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-148698106323233177875749975264087793889904143429432135486646350656318421109322754811630165462585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH2) = N3.frac (-148698106323233177875749975264087793889904143429432135486646350656318421109322754811630165462585) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-148698106323233177875749975264087793889904143429432135486646350656318421109322754811630165462585 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164024907446940376810789421449263249442738535791173966879462264750341963621781354087333190197728597 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH2)) = N3.frac (164024907446940376810789421449263249442738535791173966879462264750341963621781354087333190197728597) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164024907446940376810789421449263249442738535791173966879462264750341963621781354087333190197728597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164024907446940376810789421449263249442738535791173966879462264750341963621781354087333190197728597 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH2)) = q11EdgeS004G024082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P03AtanDown ^ 2) 1 4 q11EdgeS004G024082P03AtanH2 q11EdgeS004G024082P03AtanH1 q11EdgeS004G024082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9150ee4878600db8 : q11EdgeS004G024082P03AtanH0 = N3.frac (198533477303954260676427548095618382935845191485031821570912249111189711493431436932869275239671167611665611512175497467977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanH0_exact : hsum (-q11EdgeS004G024082P03AtanDown ^ 2) 0 6 = q11EdgeS004G024082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74044868055 : Int) * (74044868055 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P03AtanDown ^ 2) = (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) := pow_two q11EdgeS004G024082P03AtanDown
  have hBridge8 : (q11EdgeS004G024082P03AtanDown ^ 2) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P03AtanDown ^ 2)) = N3.frac (-5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P03AtanH0 = N3.frac (198533477303954260676427548095618382935845191485031821570912249111189711493431436932869275239671167611665611512175497467977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9150ee4878600db8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P03AtanH1 = N3.frac (164024907446940376810789421449263249442738535791173966879462264750341963621781354087333190197728597) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_08ee1b1f306888c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5482642485282359483025 : Int) * (164024907446940376810789421449263249442738535791173966879462264750341963621781354087333190197728597 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-299763308737700727078228148613531387542154562818388917048521342440155401865335053613416962899445408898932729726059521975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH1) = N3.frac (-299763308737700727078228148613531387542154562818388917048521342440155401865335053613416962899445408898932729726059521975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-299763308737700727078228148613531387542154562818388917048521342440155401865335053613416962899445408898932729726059521975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198533477303954260676427548095618382935845191485031821570912249111189711493431436932869275239671167611665611512175497467977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH1)) = N3.frac (198533477303954260676427548095618382935845191485031821570912249111189711493431436932869275239671167611665611512175497467977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198533477303954260676427548095618382935845191485031821570912249111189711493431436932869275239671167611665611512175497467977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198533477303954260676427548095618382935845191485031821570912249111189711493431436932869275239671167611665611512175497467977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P03AtanDown ^ 2)) * q11EdgeS004G024082P03AtanH1)) = q11EdgeS004G024082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P03AtanDown ^ 2) 0 5 q11EdgeS004G024082P03AtanH1 q11EdgeS004G024082P03AtanH0 q11EdgeS004G024082P03AtanH1_exact hBridge33
theorem q11EdgeS004G024082P03AtanP0_exact : (q11EdgeS004G024082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G024082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5d241b45e59bf2c7 : q11EdgeS004G024082P03AtanP1 = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanP1_exact : (q11EdgeS004G024082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G024082P03AtanP1 = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d241b45e59bf2c7
  have hBridge2 : q11EdgeS004G024082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74044868055 : Int) * (74044868055 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P03AtanDown ^ 2) = (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) := pow_two q11EdgeS004G024082P03AtanDown
  have hBridge10 : (q11EdgeS004G024082P03AtanDown ^ 2) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5482642485282359483025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P03AtanP0 * (q11EdgeS004G024082P03AtanDown ^ 2)) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5482642485282359483025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5482642485282359483025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P03AtanP0 * (q11EdgeS004G024082P03AtanDown ^ 2)) = q11EdgeS004G024082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P03AtanDown ^ 2) 0 q11EdgeS004G024082P03AtanP0 q11EdgeS004G024082P03AtanP1 q11EdgeS004G024082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bf6f986efcbb634d : q11EdgeS004G024082P03AtanP2 = N3.frac (30059368621423127420430729511904145263150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanP2_exact : (q11EdgeS004G024082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G024082P03AtanP2 = N3.frac (30059368621423127420430729511904145263150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf6f986efcbb634d
  have hBridge2 : q11EdgeS004G024082P03AtanP1 = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d241b45e59bf2c7
  have hBridge3 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74044868055 : Int) * (74044868055 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P03AtanDown ^ 2) = (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) := pow_two q11EdgeS004G024082P03AtanDown
  have hBridge10 : (q11EdgeS004G024082P03AtanDown ^ 2) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5482642485282359483025 : Int) * (5482642485282359483025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (30059368621423127420430729511904145263150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P03AtanP1 * (q11EdgeS004G024082P03AtanDown ^ 2)) = N3.frac (30059368621423127420430729511904145263150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30059368621423127420430729511904145263150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (30059368621423127420430729511904145263150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P03AtanP1 * (q11EdgeS004G024082P03AtanDown ^ 2)) = q11EdgeS004G024082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P03AtanDown ^ 2) 1 q11EdgeS004G024082P03AtanP1 q11EdgeS004G024082P03AtanP2 q11EdgeS004G024082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ef681ec8504642cd : q11EdgeS004G024082P03AtanP3 = N3.frac (164804771484577867340824915819720502675165986619160838057705640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanP3_exact : (q11EdgeS004G024082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G024082P03AtanP3 = N3.frac (164804771484577867340824915819720502675165986619160838057705640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef681ec8504642cd
  have hBridge2 : q11EdgeS004G024082P03AtanP2 = N3.frac (30059368621423127420430729511904145263150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bf6f986efcbb634d
  have hBridge3 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74044868055 : Int) * (74044868055 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P03AtanDown ^ 2) = (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) := pow_two q11EdgeS004G024082P03AtanDown
  have hBridge10 : (q11EdgeS004G024082P03AtanDown ^ 2) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30059368621423127420430729511904145263150625 : Int) * (5482642485282359483025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (164804771484577867340824915819720502675165986619160838057705640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P03AtanP2 * (q11EdgeS004G024082P03AtanDown ^ 2)) = N3.frac (164804771484577867340824915819720502675165986619160838057705640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164804771484577867340824915819720502675165986619160838057705640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (164804771484577867340824915819720502675165986619160838057705640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P03AtanP2 * (q11EdgeS004G024082P03AtanDown ^ 2)) = q11EdgeS004G024082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P03AtanDown ^ 2) 2 q11EdgeS004G024082P03AtanP2 q11EdgeS004G024082P03AtanP3 q11EdgeS004G024082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_659bd30a7b391f4a : q11EdgeS004G024082P03AtanP4 = N3.frac (903565641918597327849939326802460583500316617900505723271232148708066462929501437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanP4_exact : (q11EdgeS004G024082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G024082P03AtanP4 = N3.frac (903565641918597327849939326802460583500316617900505723271232148708066462929501437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_659bd30a7b391f4a
  have hBridge2 : q11EdgeS004G024082P03AtanP3 = N3.frac (164804771484577867340824915819720502675165986619160838057705640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ef681ec8504642cd
  have hBridge3 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74044868055 : Int) * (74044868055 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P03AtanDown ^ 2) = (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) := pow_two q11EdgeS004G024082P03AtanDown
  have hBridge10 : (q11EdgeS004G024082P03AtanDown ^ 2) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164804771484577867340824915819720502675165986619160838057705640625 : Int) * (5482642485282359483025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (903565641918597327849939326802460583500316617900505723271232148708066462929501437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P03AtanP3 * (q11EdgeS004G024082P03AtanDown ^ 2)) = N3.frac (903565641918597327849939326802460583500316617900505723271232148708066462929501437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (903565641918597327849939326802460583500316617900505723271232148708066462929501437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (903565641918597327849939326802460583500316617900505723271232148708066462929501437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P03AtanP3 * (q11EdgeS004G024082P03AtanDown ^ 2)) = q11EdgeS004G024082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P03AtanDown ^ 2) 3 q11EdgeS004G024082P03AtanP3 q11EdgeS004G024082P03AtanP4 q11EdgeS004G024082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c8c1a57f77d3cf97 : q11EdgeS004G024082P03AtanP5 = N3.frac (4953927376624328948808838468424324900730285196907913426546713813713601873224931711367843761226916021494140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanP5_exact : (q11EdgeS004G024082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G024082P03AtanP5 = N3.frac (4953927376624328948808838468424324900730285196907913426546713813713601873224931711367843761226916021494140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8c1a57f77d3cf97
  have hBridge2 : q11EdgeS004G024082P03AtanP4 = N3.frac (903565641918597327849939326802460583500316617900505723271232148708066462929501437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_659bd30a7b391f4a
  have hBridge3 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74044868055 : Int) * (74044868055 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P03AtanDown ^ 2) = (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) := pow_two q11EdgeS004G024082P03AtanDown
  have hBridge10 : (q11EdgeS004G024082P03AtanDown ^ 2) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (903565641918597327849939326802460583500316617900505723271232148708066462929501437890625 : Int) * (5482642485282359483025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4953927376624328948808838468424324900730285196907913426546713813713601873224931711367843761226916021494140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P03AtanP4 * (q11EdgeS004G024082P03AtanDown ^ 2)) = N3.frac (4953927376624328948808838468424324900730285196907913426546713813713601873224931711367843761226916021494140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4953927376624328948808838468424324900730285196907913426546713813713601873224931711367843761226916021494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4953927376624328948808838468424324900730285196907913426546713813713601873224931711367843761226916021494140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P03AtanP4 * (q11EdgeS004G024082P03AtanDown ^ 2)) = q11EdgeS004G024082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P03AtanDown ^ 2) 4 q11EdgeS004G024082P03AtanP4 q11EdgeS004G024082P03AtanP5 q11EdgeS004G024082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1d3ae2d0c9ff7c31 : q11EdgeS004G024082P03AtanP6 = N3.frac (27160612704083930152361767922108740027682294312038754558246668755853755675971393342303560975707638384999952116733628459941650390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanP6_exact : (q11EdgeS004G024082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G024082P03AtanP6 = N3.frac (27160612704083930152361767922108740027682294312038754558246668755853755675971393342303560975707638384999952116733628459941650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d3ae2d0c9ff7c31
  have hBridge2 : q11EdgeS004G024082P03AtanP5 = N3.frac (4953927376624328948808838468424324900730285196907913426546713813713601873224931711367843761226916021494140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c8c1a57f77d3cf97
  have hBridge3 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74044868055 : Int) * (74044868055 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5482642485282359483025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P03AtanDown ^ 2) = (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanDown) := pow_two q11EdgeS004G024082P03AtanDown
  have hBridge10 : (q11EdgeS004G024082P03AtanDown ^ 2) = N3.frac (5482642485282359483025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4953927376624328948808838468424324900730285196907913426546713813713601873224931711367843761226916021494140625 : Int) * (5482642485282359483025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27160612704083930152361767922108740027682294312038754558246668755853755675971393342303560975707638384999952116733628459941650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P03AtanP5 * (q11EdgeS004G024082P03AtanDown ^ 2)) = N3.frac (27160612704083930152361767922108740027682294312038754558246668755853755675971393342303560975707638384999952116733628459941650390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27160612704083930152361767922108740027682294312038754558246668755853755675971393342303560975707638384999952116733628459941650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27160612704083930152361767922108740027682294312038754558246668755853755675971393342303560975707638384999952116733628459941650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P03AtanP5 * (q11EdgeS004G024082P03AtanDown ^ 2)) = q11EdgeS004G024082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P03AtanDown ^ 2) 5 q11EdgeS004G024082P03AtanP5 q11EdgeS004G024082P03AtanP6 q11EdgeS004G024082P03AtanP5_exact hBridge19
def q11EdgeS004G024082P03AtanSeries : QI := ⟨((231031776868295482032033024235286970394219047529925362564454759564481297115183496180449162957061292716220665383638339044521560473790012832705937524876119626805 : Rat) / (1001 * 2 ^ 520)), ((231031776871420662040912863354010586950567479539248306958271984052824527265046119545289325483211432872771040096317574640684920891667798513303755704637149686731 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G024082P03AtanShifted : QI := ⟨((869773250139205574148659603218656149269446091266324983496788190228457182994957819567871580743413492812791330510690299215668417133023315946070809243625575775672821054419868857 : Rat) / (477313995361328125 * 2 ^ 520)), ((173954650028139155220921082931216255900517872099935450886661236149793090127897866587501864260544944790837162034605548475424475626858075612352341411747241185117530948741764059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G024082P03AtanPositive : QI := ⟨((340742527270982998778478219910237043142358412654107361510845037776265068853984392359356045688341440797755656320902298067025062494469304285583297965555313129182133934194813989 : Rat) / (95462799072265625 * 2 ^ 520)), ((1703712636356405195856528570984870440974643339720200145369165326122056381550135411815078543826521133203768144672894508649849367400642802621307953827393273991941458000555434823 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G024082P03AtanValue : QI := ⟨((1143389651741 : Rat) / 1099511627776), ((1143389651743 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b17fa49ac7a20929 : q11EdgeS004G024082P03AtanSeries.lo = N3.frac (231031776868295482032033024235286970394219047529925362564454759564481297115183496180449162957061292716220665383638339044521560473790012832705937524876119626805) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_313d01ee1f2740d7 : q11EdgeS004G024082P03AtanSeries.hi = N3.frac (231031776871420662040912863354010586950567479539248306958271984052824527265046119545289325483211432872771040096317574640684920891667798513303755704637149686731) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanSeries_exact : atser q11EdgeS004G024082P03AtanRatio = q11EdgeS004G024082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082P03AtanRatio q11EdgeS004G024082P03AtanDown q11EdgeS004G024082P03AtanUp q11EdgeS004G024082P03AtanH0 q11EdgeS004G024082P03AtanP6 q11EdgeS004G024082P03AtanSeries
    q11EdgeS004G024082P03AtanDown_exact q11EdgeS004G024082P03AtanUp_exact q11EdgeS004G024082P03AtanH0_exact q11EdgeS004G024082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P03AtanDown = N3.frac (74044868055) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082P03AtanUp = N3.frac (9255608507) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G024082P03AtanH0 = N3.frac (198533477303954260676427548095618382935845191485031821570912249111189711493431436932869275239671167611665611512175497467977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9150ee4878600db8
  have hBridge7 : q11EdgeS004G024082P03AtanP6 = N3.frac (27160612704083930152361767922108740027682294312038754558246668755853755675971393342303560975707638384999952116733628459941650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d3ae2d0c9ff7c31
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (74044868055 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74044868055 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G024082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (74044868055 : Int) * (198533477303954260676427548095618382935845191485031821570912249111189711493431436932869275239671167611665611512175497467977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (14700385131471630361541152847507229688117120733415390735694500311421333211604647746883359377684930107393569683199923736020343552774735 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanH0) = N3.frac (14700385131471630361541152847507229688117120733415390735694500311421333211604647746883359377684930107393569683199923736020343552774735) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (74044868055 : Int) * (27160612704083930152361767922108740027682294312038754558246668755853755675971393342303560975707638384999952116733628459941650390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2011103983966851367777463152419073172712032529794586579311904400170482347903509153985372622202919144472974745664859476897772356172767333984375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanP6) = N3.frac (2011103983966851367777463152419073172712032529794586579311904400170482347903509153985372622202919144472974745664859476897772356172767333984375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2011103983966851367777463152419073172712032529794586579311904400170482347903509153985372622202919144472974745664859476897772356172767333984375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2011103983966851367777463152419073172712032529794586579311904400170482347903509153985372622202919144472974745664859476897772356172767333984375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanP6) / (13 : Rat)) = N3.frac (2011103983966851367777463152419073172712032529794586579311904400170482347903509153985372622202919144472974745664859476897772356172767333984375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((14700385131471630361541152847507229688117120733415390735694500311421333211604647746883359377684930107393569683199923736020343552774735 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2011103983966851367777463152419073172712032529794586579311904400170482347903509153985372622202919144472974745664859476897772356172767333984375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (231031776868295482032033024235286970394219047529925362564454759564481297115183496180449162957061292716220665383638339044521560473790012832705937524876119626805 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanH0) - ((q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanP6) / (13 : Rat))) = N3.frac (231031776868295482032033024235286970394219047529925362564454759564481297115183496180449162957061292716220665383638339044521560473790012832705937524876119626805) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((14700385131471630361541152847507229688117120733415390735694500311421333211604647746883359377684930107393569683199923736020343552774735 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2011103983966851367777463152419073172712032529794586579311904400170482347903509153985372622202919144472974745664859476897772356172767333984375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (231031776868295791742046555130397608123544520067193960217464347930814511148461122434730740097471006463604484633186587882632392862149455089648788131045553220555 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanH0) + ((q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanP6) / (13 : Rat))) = N3.frac (231031776868295791742046555130397608123544520067193960217464347930814511148461122434730740097471006463604484633186587882632392862149455089648788131045553220555) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9255608507 : Int) * 1099511627776 - (74044868055 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G024082P03AtanUp - q11EdgeS004G024082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((231031776868295791742046555130397608123544520067193960217464347930814511148461122434730740097471006463604484633186587882632392862149455089648788131045553220555 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (231031776871420662040912863354010586950567479539248306958271984052824527265046119545289325483211432872771040096317574640684920891667798513303755704637149686731 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanH0) + ((q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P03AtanUp - q11EdgeS004G024082P03AtanDown)) = N3.frac (231031776871420662040912863354010586950567479539248306958271984052824527265046119545289325483211432872771040096317574640684920891667798513303755704637149686731) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G024082P03AtanSeries.lo = N3.frac (231031776868295482032033024235286970394219047529925362564454759564481297115183496180449162957061292716220665383638339044521560473790012832705937524876119626805) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b17fa49ac7a20929
  have hBridge52 : q11EdgeS004G024082P03AtanSeries.hi = N3.frac (231031776871420662040912863354010586950567479539248306958271984052824527265046119545289325483211432872771040096317574640684920891667798513303755704637149686731) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_313d01ee1f2740d7
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (231031776868295482032033024235286970394219047529925362564454759564481297115183496180449162957061292716220665383638339044521560473790012832705937524876119626805 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (231031776868295482032033024235286970394219047529925362564454759564481297115183496180449162957061292716220665383638339044521560473790012832705937524876119626805 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanH0) - ((q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanP6) / (13 : Rat))) = q11EdgeS004G024082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (231031776871420662040912863354010586950567479539248306958271984052824527265046119545289325483211432872771040096317574640684920891667798513303755704637149686731 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (231031776871420662040912863354010586950567479539248306958271984052824527265046119545289325483211432872771040096317574640684920891667798513303755704637149686731 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanH0) + ((q11EdgeS004G024082P03AtanDown * q11EdgeS004G024082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P03AtanUp - q11EdgeS004G024082P03AtanDown)) = q11EdgeS004G024082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_21d7754d35726921 : q11EdgeS004G024082P03AtanShifted.lo = N3.frac (869773250139205574148659603218656149269446091266324983496788190228457182994957819567871580743413492812791330510690299215668417133023315946070809243625575775672821054419868857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73afac1a252f9213 : q11EdgeS004G024082P03AtanShifted.hi = N3.frac (173954650028139155220921082931216255900517872099935450886661236149793090127897866587501864260544944790837162034605548475424475626858075612352341411747241185117530948741764059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanShifted_exact : atanS q11EdgeS004G024082P03AtanReduced = q11EdgeS004G024082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082P03AtanReduced q11EdgeS004G024082P03AtanRatio q11EdgeS004G024082P03AtanIndex q11EdgeS004G024082P03AtanSeries q11EdgeS004G024082P03AtanShifted
    q11EdgeS004G024082P03AtanIndex_exact q11EdgeS004G024082P03AtanRatio_exact q11EdgeS004G024082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082P03AtanSeries.lo = N3.frac (231031776868295482032033024235286970394219047529925362564454759564481297115183496180449162957061292716220665383638339044521560473790012832705937524876119626805) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b17fa49ac7a20929
  have hBridge9 : q11EdgeS004G024082P03AtanSeries.hi = N3.frac (231031776871420662040912863354010586950567479539248306958271984052824527265046119545289325483211432872771040096317574640684920891667798513303755704637149686731) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_313d01ee1f2740d7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (231031776868295482032033024235286970394219047529925362564454759564481297115183496180449162957061292716220665383638339044521560473790012832705937524876119626805 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (869773250139205574148659603218656149269446091266324983496788190228457182994957819567871580743413492812791330510690299215668417133023315946070809243625575775672821054419868857 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G024082P03AtanSeries.lo) = N3.frac (869773250139205574148659603218656149269446091266324983496788190228457182994957819567871580743413492812791330510690299215668417133023315946070809243625575775672821054419868857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (231031776871420662040912863354010586950567479539248306958271984052824527265046119545289325483211432872771040096317574640684920891667798513303755704637149686731 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (173954650028139155220921082931216255900517872099935450886661236149793090127897866587501864260544944790837162034605548475424475626858075612352341411747241185117530948741764059 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G024082P03AtanSeries.hi) = N3.frac (173954650028139155220921082931216255900517872099935450886661236149793090127897866587501864260544944790837162034605548475424475626858075612352341411747241185117530948741764059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082P03AtanShifted.lo = N3.frac (869773250139205574148659603218656149269446091266324983496788190228457182994957819567871580743413492812791330510690299215668417133023315946070809243625575775672821054419868857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d7754d35726921
  have hBridge21 : q11EdgeS004G024082P03AtanShifted.hi = N3.frac (173954650028139155220921082931216255900517872099935450886661236149793090127897866587501864260544944790837162034605548475424475626858075612352341411747241185117530948741764059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73afac1a252f9213
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (869773250139205574148659603218656149269446091266324983496788190228457182994957819567871580743413492812791330510690299215668417133023315946070809243625575775672821054419868857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (869773250139205574148659603218656149269446091266324983496788190228457182994957819567871580743413492812791330510690299215668417133023315946070809243625575775672821054419868857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G024082P03AtanSeries.lo) = q11EdgeS004G024082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (173954650028139155220921082931216255900517872099935450886661236149793090127897866587501864260544944790837162034605548475424475626858075612352341411747241185117530948741764059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (173954650028139155220921082931216255900517872099935450886661236149793090127897866587501864260544944790837162034605548475424475626858075612352341411747241185117530948741764059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G024082P03AtanSeries.hi) = q11EdgeS004G024082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e1f5cd4b7e4c204a : q11EdgeS004G024082P03AtanPositive.lo = N3.frac (340742527270982998778478219910237043142358412654107361510845037776265068853984392359356045688341440797755656320902298067025062494469304285583297965555313129182133934194813989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_277ae7b1267cf071 : q11EdgeS004G024082P03AtanPositive.hi = N3.frac (1703712636356405195856528570984870440974643339720200145369165326122056381550135411815078543826521133203768144672894508649849367400642802621307953827393273991941458000555434823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P03AtanPositive_exact : atanP q11EdgeS004G024082P03AtanMagnitude = q11EdgeS004G024082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082P03AtanMagnitude q11EdgeS004G024082P03AtanReduced q11EdgeS004G024082P03AtanShifted q11EdgeS004G024082P03AtanPositive
    q11EdgeS004G024082P03AtanReduced_exact q11EdgeS004G024082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P03AtanMagnitude = N3.frac (2054660091228503376831) (1206316613487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1206316613487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1206316613487499999999 rfl
  have hInt7 : (1 : Int) * 1206316613487500000000 < (2054660091228503376831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 848343477741003376830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082P03AtanShifted.lo = N3.frac (869773250139205574148659603218656149269446091266324983496788190228457182994957819567871580743413492812791330510690299215668417133023315946070809243625575775672821054419868857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21d7754d35726921
  have hBridge24 : q11EdgeS004G024082P03AtanShifted.hi = N3.frac (173954650028139155220921082931216255900517872099935450886661236149793090127897866587501864260544944790837162034605548475424475626858075612352341411747241185117530948741764059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73afac1a252f9213
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (173954650028139155220921082931216255900517872099935450886661236149793090127897866587501864260544944790837162034605548475424475626858075612352341411747241185117530948741764059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (340742527270982998778478219910237043142358412654107361510845037776265068853984392359356045688341440797755656320902298067025062494469304285583297965555313129182133934194813989 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P03AtanShifted.hi) = N3.frac (340742527270982998778478219910237043142358412654107361510845037776265068853984392359356045688341440797755656320902298067025062494469304285583297965555313129182133934194813989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (869773250139205574148659603218656149269446091266324983496788190228457182994957819567871580743413492812791330510690299215668417133023315946070809243625575775672821054419868857 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1703712636356405195856528570984870440974643339720200145369165326122056381550135411815078543826521133203768144672894508649849367400642802621307953827393273991941458000555434823 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P03AtanShifted.lo) = N3.frac (1703712636356405195856528570984870440974643339720200145369165326122056381550135411815078543826521133203768144672894508649849367400642802621307953827393273991941458000555434823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082P03AtanPositive.lo = N3.frac (340742527270982998778478219910237043142358412654107361510845037776265068853984392359356045688341440797755656320902298067025062494469304285583297965555313129182133934194813989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1f5cd4b7e4c204a
  have hBridge46 : q11EdgeS004G024082P03AtanPositive.hi = N3.frac (1703712636356405195856528570984870440974643339720200145369165326122056381550135411815078543826521133203768144672894508649849367400642802621307953827393273991941458000555434823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_277ae7b1267cf071
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (340742527270982998778478219910237043142358412654107361510845037776265068853984392359356045688341440797755656320902298067025062494469304285583297965555313129182133934194813989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (340742527270982998778478219910237043142358412654107361510845037776265068853984392359356045688341440797755656320902298067025062494469304285583297965555313129182133934194813989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P03AtanShifted.hi) = q11EdgeS004G024082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1703712636356405195856528570984870440974643339720200145369165326122056381550135411815078543826521133203768144672894508649849367400642802621307953827393273991941458000555434823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1703712636356405195856528570984870440974643339720200145369165326122056381550135411815078543826521133203768144672894508649849367400642802621307953827393273991941458000555434823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P03AtanShifted.lo) = q11EdgeS004G024082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082P03AtanValue_exact : atanI q11EdgeS004G024082P03AtanArgument = q11EdgeS004G024082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082P03AtanArgument q11EdgeS004G024082P03AtanMagnitude q11EdgeS004G024082P03AtanPositive q11EdgeS004G024082P03AtanValue
    q11EdgeS004G024082P03AtanMagnitude_exact q11EdgeS004G024082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P03AtanArgument = N3.frac (2054660091228503376831) (1206316613487500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1206316613487500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1206316613487499999999 rfl
  have hInt7 : (0 : Int) * 1206316613487500000000 ≤ (2054660091228503376831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2054660091228503376831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P03AtanPositive.lo = N3.frac (340742527270982998778478219910237043142358412654107361510845037776265068853984392359356045688341440797755656320902298067025062494469304285583297965555313129182133934194813989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1f5cd4b7e4c204a
  have hBridge10 : q11EdgeS004G024082P03AtanPositive.hi = N3.frac (1703712636356405195856528570984870440974643339720200145369165326122056381550135411815078543826521133203768144672894508649849367400642802621307953827393273991941458000555434823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_277ae7b1267cf071
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1143389651741 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (340742527270982998778478219910237043142358412654107361510845037776265068853984392359356045688341440797755656320902298067025062494469304285583297965555313129182133934194813989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 46131299610270410586599397737303352240384079820158492415844199357026281369942122582101218356041987454594441404121261845035802118549715038330335792920287963786796942925758464 rfl
  have hInt13 : (340742527270982998778478219910237043142358412654107361510845037776265068853984392359356045688341440797755656320902298067025062494469304285583297965555313129182133934194813989 : Int) * 1099511627776 < ((1143389651741 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 281535100240133390601720890915139322896501788988752293011433266589396711650165800361714117885781018676209315677047501262986845261693412806307849818776249636213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G024082P03AtanPositive.lo) = N3.frac (1143389651741) 1099511627776 := root129_rdn_cert (1143389651741 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1143389651743 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1703712636356405195856528570984870440974643339720200145369165326122056381550135411815078543826521133203768144672894508649849367400642802621307953827393273991941458000555434823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 230818886103116638879338012583147817686201743150443884495853635225446708097168732506816552623041108276111889073028396159344871044797372170731184537475496689444454360204443647 rfl
  have hInt17 : (1703712636356405195856528570984870440974643339720200145369165326122056381550135411815078543826521133203768144672894508649849367400642802621307953827393273991941458000555434823 : Int) * 1099511627776 ≤ (1143389651743 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1407513113148902367062263430679065557998227600894110042640533694506668257003370882212260128586073922377906896332815419380768365856418267052459743521007191310555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G024082P03AtanPositive.hi) = N3.frac (1143389651743) 1099511627776 := root129_rup_cert (1143389651743 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082P03AtanValue.lo = N3.frac (1143389651741) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G024082P03AtanValue.hi = N3.frac (1143389651743) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1143389651741 : Int) * 1099511627776 = (1143389651741 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082P03AtanPositive.lo) = q11EdgeS004G024082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1143389651743 : Int) * 1099511627776 = (1143389651743 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082P03AtanPositive.hi) = q11EdgeS004G024082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082P03 : EV := ⟨⟨((17672584273 : Rat) / 137438953472), ((70690337101 : Rat) / 549755813888)⟩, ⟨((529500848721 : Rat) / 1099511627776), ((132375212183 : Rat) / 274877906944)⟩, ⟨((1143389651741 : Rat) / 1099511627776), ((1143389651743 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G024082P03AtU_exact : edge q11EdgeS004G024082P03U q11EdgeS004G024082Y = q11EdgeS004G024082P03 := by
  refine q11Edge082_exact q11EdgeS004G024082P03U q11EdgeS004G024082Y q11EdgeS004G024082P03LogArgument q11EdgeS004G024082P03AtanArgument q11EdgeS004G024082P03LogValue q11EdgeS004G024082P03AtanValue q11EdgeS004G024082P03
    q11EdgeS004G024082P03LogArgument_exact q11EdgeS004G024082P03AtanArgument_exact q11EdgeS004G024082P03LogValue_exact q11EdgeS004G024082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P03U = N3.frac (2054660091228503376831) (1471994206361579751250) := rfl
  have hBridge5 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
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
  have hInt17 : 0 < (1471994206361579751250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1471994206361579751249 rfl
  have hInt18 : (0 : Int) * 1471994206361579751250 ≤ (2054660091228503376831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2054660091228503376831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082P03LogValue.lo = N3.frac (529500848721) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G024082P03LogValue.hi = N3.frac (132375212183) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (529500848721 : Int) * (1099511627776 : Int) = (529500848721 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.lo) = N3.frac (529500848721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (132375212183 : Int) * (274877906944 : Int) = (132375212183 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.hi) = N3.frac (132375212183) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082P03AtanValue.lo = N3.frac (1143389651741) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G024082P03AtanValue.hi = N3.frac (1143389651743) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((529500848721 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-570010779055 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.lo) - (1 : Rat)) = N3.frac (-570010779055) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1471994206361579751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (323694949182692361344745734144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2054660091228503376831 : Int) * (-570010779055 : Int) * (323694949182692361344745734144000 : Int) = (-234235679858875316369827309414941 : Int) * 1471994206361579751250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.lo) - (1 : Rat))) = N3.frac (-234235679858875316369827309414941) (323694949182692361344745734144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (1143389651741 : Int) * (10115467161959136292023304192 : Int) = (8620562078655344552854609375 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082P03AtanValue.lo) = N3.frac (8620562078655344552854609375) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (323694949182692361344745734144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (323694949182692361344745734144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-234235679858875316369827309414941 : Int) * 10115467161959136292023304192 + (8620562078655344552854609375 : Int) * 323694949182692361344745734144000) * (323694949182692361344745734144000 : Int) = (41622306658095709321520190585059 : Int) * 323694949182692361344745734144000 * 10115467161959136292023304192 := rfl
  have hBridge57 : ((q11EdgeS004G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P03AtanValue.lo)) = N3.frac (41622306658095709321520190585059) (323694949182692361344745734144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((132375212183 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-142502694761 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.hi) - (1 : Rat)) = N3.frac (-142502694761) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1471994206361579751250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (404618686478365451680932167680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2054660091228503376831 : Int) * (-142502694761 : Int) * (404618686478365451680932167680000 : Int) = (-292794599817943830211405752482391 : Int) * 1471994206361579751250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS004G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.hi) - (1 : Rat))) = N3.frac (-292794599817943830211405752482391) (404618686478365451680932167680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (1143389651743 : Int) * (10115467161959136292023304192 : Int) = (8620562078670423510523203125 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082P03AtanValue.hi) = N3.frac (8620562078670423510523203125) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (404618686478365451680932167680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (404618686478365451680932167680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-292794599817943830211405752482391 : Int) * 10115467161959136292023304192 + (8620562078670423510523203125 : Int) * 404618686478365451680932167680000) * (404618686478365451680932167680000 : Int) = (52027883328873110209522372517609 : Int) * 404618686478365451680932167680000 * 10115467161959136292023304192 := rfl
  have hBridge77 : ((q11EdgeS004G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P03AtanValue.hi)) = N3.frac (52027883328873110209522372517609) (404618686478365451680932167680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (323694949182692361344745734144000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (141380674184 : Int) * 323694949182692361344745734144000 ≤ (41622306658095709321520190585059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29990213318908557691222736502784 rfl
  have hInt80 : (41622306658095709321520190585059 : Int) * 1099511627776 < ((141380674184 : Int)+1) * 323694949182692361344745734144000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293704735863783803653522997641215 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P03AtanValue.lo))) = N3.frac (141380674184) 1099511627776 := root129_rdn_cert (141380674184 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (404618686478365451680932167680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((141380674202 : Int)-1) * 404618686478365451680932167680000 < (52027883328873110209522372517609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34736987111709619578936789827583 rfl
  have hInt84 : (52027883328873110209522372517609 : Int) * 1099511627776 ≤ (141380674202 : Int) * 404618686478365451680932167680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 369881699366655832101995377852416 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P03AtanValue.hi))) = N3.frac (141380674202) 1099511627776 := root129_rup_cert (141380674202 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082P03.g.lo = N3.frac (17672584273) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (141380674184 : Int) * 137438953472 = (17672584273 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P03AtanValue.lo))) = q11EdgeS004G024082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082P03.g.hi = N3.frac (70690337101) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (141380674202 : Int) * 549755813888 = (70690337101 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P03AtanValue.hi))) = q11EdgeS004G024082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082P03.l.lo = N3.frac (529500848721) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (529500848721 : Int) * 1099511627776 = (529500848721 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.lo) = q11EdgeS004G024082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082P03.l.hi = N3.frac (132375212183) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (132375212183 : Int) * 274877906944 = (132375212183 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P03LogValue.hi) = q11EdgeS004G024082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082P03.a.lo = N3.frac (1143389651741) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1143389651741 : Int) * 1099511627776 = (1143389651741 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G024082P03AtanValue.lo = q11EdgeS004G024082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082P03.a.hi = N3.frac (1143389651743) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1143389651743 : Int) * 1099511627776 = (1143389651743 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G024082P03AtanValue.hi = q11EdgeS004G024082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082P03_exact : edge (q11EdgeS004G024082X - pinnedEdge 3) q11EdgeS004G024082Y = q11EdgeS004G024082P03 := by
  rw [q11EdgeS004G024082P03U_exact]
  exact q11EdgeS004G024082P03AtU_exact

end Li2Lean.P0.Q11Data
end
