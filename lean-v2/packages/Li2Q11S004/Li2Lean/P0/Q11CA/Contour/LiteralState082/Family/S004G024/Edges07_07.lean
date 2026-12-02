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
def q11EdgeS004G024082P07U : Rat := ((659331494023856750603 : Rat) / 735997103180789875625)
def q11EdgeS004G024082P07LogArgument : Rat := ((798517962005718666762855988813333740863609 : Rat) / 541691735890514258456145607878502969140625)
def q11EdgeS004G024082P07AtanArgument : Rat := ((659331494023856750603 : Rat) / 603158306743750000000)
theorem q11EdgeS004G024082P07U_exact : q11EdgeS004G024082X - pinnedEdge 7 = q11EdgeS004G024082P07U := by
  have hBridge1 : q11EdgeS004G024082X = N3.frac (11898625880817962885449) (5887976825446319005000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5887976825446319005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (735997103180789875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11898625880817962885449 : Int) * 32 - (36 : Int) * 5887976825446319005000) * (735997103180789875625 : Int) = (659331494023856750603 : Int) * 5887976825446319005000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G024082X - pinnedEdge 7) = N3.frac (659331494023856750603) (735997103180789875625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G024082P07U = N3.frac (659331494023856750603) (735997103180789875625) := rfl
  have hInt9 : (735997103180789875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (735997103180789875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (659331494023856750603 : Int) * 735997103180789875625 = (659331494023856750603 : Int) * 735997103180789875625 := rfl
  have hBridge12 : (q11EdgeS004G024082X - pinnedEdge 7) = q11EdgeS004G024082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G024082P07LogArgument_exact : q11EdgeS004G024082P07U ^ 2 + q11EdgeS004G024082Y ^ 2 = q11EdgeS004G024082P07LogArgument := by
  have hBridge1 : q11EdgeS004G024082P07U = N3.frac (659331494023856750603) (735997103180789875625) := rfl
  have hInt2 : (735997103180789875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (735997103180789875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (541691735890514258456145607878502969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (659331494023856750603 : Int) * (659331494023856750603 : Int) * (541691735890514258456145607878502969140625 : Int) = (434718019011731050034691926313333740863609 : Int) * 735997103180789875625 * 735997103180789875625 := rfl
  have hBridge6 : (q11EdgeS004G024082P07U * q11EdgeS004G024082P07U) = N3.frac (434718019011731050034691926313333740863609) (541691735890514258456145607878502969140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07U ^ 2) = (q11EdgeS004G024082P07U * q11EdgeS004G024082P07U) := pow_two q11EdgeS004G024082P07U
  have hBridge8 : (q11EdgeS004G024082P07U ^ 2) = N3.frac (434718019011731050034691926313333740863609) (541691735890514258456145607878502969140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt10 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965053290790000000 : Int) * (965053290790000000 : Int) * (1386730843879716501647732756168967601 : Int) = (931327854064608298824100000000000000 : Int) * 1177595365089263801 * 1177595365089263801 := rfl
  have hBridge14 : (q11EdgeS004G024082Y * q11EdgeS004G024082Y) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G024082Y ^ 2) = (q11EdgeS004G024082Y * q11EdgeS004G024082Y) := pow_two q11EdgeS004G024082Y
  have hBridge16 : (q11EdgeS004G024082Y ^ 2) = N3.frac (931327854064608298824100000000000000) (1386730843879716501647732756168967601) := hBridge15.trans hBridge14
  have hInt17 : (541691735890514258456145607878502969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1386730843879716501647732756168967601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (541691735890514258456145607878502969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((434718019011731050034691926313333740863609 : Int) * 1386730843879716501647732756168967601 + (931327854064608298824100000000000000 : Int) * 541691735890514258456145607878502969140625) * (541691735890514258456145607878502969140625 : Int) = (798517962005718666762855988813333740863609 : Int) * 541691735890514258456145607878502969140625 * 1386730843879716501647732756168967601 := rfl
  have hBridge21 : ((q11EdgeS004G024082P07U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = N3.frac (798517962005718666762855988813333740863609) (541691735890514258456145607878502969140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G024082P07LogArgument = N3.frac (798517962005718666762855988813333740863609) (541691735890514258456145607878502969140625) := rfl
  have hInt23 : (541691735890514258456145607878502969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (541691735890514258456145607878502969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (798517962005718666762855988813333740863609 : Int) * 541691735890514258456145607878502969140625 = (798517962005718666762855988813333740863609 : Int) * 541691735890514258456145607878502969140625 := rfl
  have hBridge26 : ((q11EdgeS004G024082P07U ^ 2) + (q11EdgeS004G024082Y ^ 2)) = q11EdgeS004G024082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G024082P07AtanArgument_exact : q11EdgeS004G024082P07U / q11EdgeS004G024082Y = q11EdgeS004G024082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G024082P07U = N3.frac (659331494023856750603) (735997103180789875625) := rfl
  have hBridge2 : q11EdgeS004G024082Y = N3.frac (965053290790000000) (1177595365089263801) := rfl
  have hInt3 : (735997103180789875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (603158306743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965053290790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (659331494023856750603 : Int) * 1177595365089263801 * (603158306743750000000 : Int) = (659331494023856750603 : Int) * 735997103180789875625 * (965053290790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G024082P07U / q11EdgeS004G024082Y) = N3.frac (659331494023856750603) (603158306743750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G024082P07AtanArgument = N3.frac (659331494023856750603) (603158306743750000000) := rfl
  have hInt10 : (603158306743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (603158306743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (659331494023856750603 : Int) * 603158306743750000000 = (659331494023856750603 : Int) * 603158306743750000000 := rfl
  have hBridge13 : (q11EdgeS004G024082P07U / q11EdgeS004G024082Y) = q11EdgeS004G024082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G024082P07LogK : Int := 1
def q11EdgeS004G024082P07LogDown : Rat := ((405202685421 : Rat) / 549755813888)
def q11EdgeS004G024082P07LogUp : Rat := ((810405370843 : Rat) / 1099511627776)
def q11EdgeS004G024082P07LogY : Rat := ((-144553128467 : Rat) / 954958499309)
theorem q11EdgeS004G024082P07LogK_exact : logRed q11EdgeS004G024082P07LogArgument = q11EdgeS004G024082P07LogK := by
  have hBridge1 : q11EdgeS004G024082P07LogArgument = N3.frac (798517962005718666762855988813333740863609) (541691735890514258456145607878502969140625) := rfl
  have hInt2 : (541691735890514258456145607878502969140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (28691350014433570676720022380462356982039 : Int) * 798517962005718666762855988813333740863609 + (-42294457941202340590542702086911090771710 : Int) * 541691735890514258456145607878502969140625 = 1 := rfl
  have hBridge4 : q11EdgeS004G024082P07LogArgument.num = (798517962005718666762855988813333740863609 : Int) ∧ q11EdgeS004G024082P07LogArgument.den = (541691735890514258456145607878502969140625 : Nat) := N3.canonical hInt2 (28691350014433570676720022380462356982039) (-42294457941202340590542702086911090771710) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 798517962005718666762855988813333740863609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (798517962005718666762855988813333740863609 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 798517962005718666762855988813333740863609 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 541691735890514258456145607878502969140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (541691735890514258456145607878502969140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 541691735890514258456145607878502969140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (541691735890514258456145607878502969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1083383471781028516912291215757005938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (798517962005718666762855988813333740863609 : Int) * 1 * (1083383471781028516912291215757005938281250 : Int) = (798517962005718666762855988813333740863609 : Int) * 541691735890514258456145607878502969140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G024082P07LogArgument / pow2z (1 : Int)) = N3.frac (798517962005718666762855988813333740863609) (1083383471781028516912291215757005938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1083383471781028516912291215757005938281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083383471781028516912291215757005938281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (798517962005718666762855988813333740863609 : Int) * 3 ≤ (4 : Int) * 1083383471781028516912291215757005938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1937980001106958067360596896588022530534173 rfl
  have hBridge42 : (q11EdgeS004G024082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1083383471781028516912291215757005938281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083383471781028516912291215757005938281249 rfl
  have hInt45 : (2 : Int) * 1083383471781028516912291215757005938281250 ≤ (798517962005718666762855988813333740863609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228786942455098966463985534925989346028327 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G024082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G024082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G024082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 798517962005718666762855988813333740863609 : Int) - (Nat.log2 541691735890514258456145607878502969140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G024082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G024082P07LogDown_exact : rdn (q11EdgeS004G024082P07LogArgument / pow2z q11EdgeS004G024082P07LogK) = q11EdgeS004G024082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G024082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P07LogArgument = N3.frac (798517962005718666762855988813333740863609) (541691735890514258456145607878502969140625) := rfl
  have hInt10 : (541691735890514258456145607878502969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1083383471781028516912291215757005938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (798517962005718666762855988813333740863609 : Int) * 1 * (1083383471781028516912291215757005938281250 : Int) = (798517962005718666762855988813333740863609 : Int) * 541691735890514258456145607878502969140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P07LogArgument / pow2z q11EdgeS004G024082P07LogK) = N3.frac (798517962005718666762855988813333740863609) (1083383471781028516912291215757005938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1083383471781028516912291215757005938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (810405370842 : Int) * 1083383471781028516912291215757005938281250 ≤ (798517962005718666762855988813333740863609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 483995644653665341363196857677529246691084 rfl
  have hInt18 : (798517962005718666762855988813333740863609 : Int) * 1099511627776 < ((810405370842 : Int)+1) * 1083383471781028516912291215757005938281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599387827127363175549094358079476691590165 rfl
  have hBridge19 : (rdn (q11EdgeS004G024082P07LogArgument / pow2z q11EdgeS004G024082P07LogK)) = N3.frac (810405370842) 1099511627776 := root129_rdn_cert (810405370842 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P07LogDown = N3.frac (405202685421) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (810405370842 : Int) * 549755813888 = (405202685421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G024082P07LogArgument / pow2z q11EdgeS004G024082P07LogK)) = q11EdgeS004G024082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P07LogUp_exact : rup (q11EdgeS004G024082P07LogArgument / pow2z q11EdgeS004G024082P07LogK) = q11EdgeS004G024082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G024082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G024082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G024082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P07LogArgument = N3.frac (798517962005718666762855988813333740863609) (541691735890514258456145607878502969140625) := rfl
  have hInt10 : (541691735890514258456145607878502969140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1083383471781028516912291215757005938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (798517962005718666762855988813333740863609 : Int) * 1 * (1083383471781028516912291215757005938281250 : Int) = (798517962005718666762855988813333740863609 : Int) * 541691735890514258456145607878502969140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P07LogArgument / pow2z q11EdgeS004G024082P07LogK) = N3.frac (798517962005718666762855988813333740863609) (1083383471781028516912291215757005938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1083383471781028516912291215757005938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((810405370843 : Int)-1) * 1083383471781028516912291215757005938281250 < (798517962005718666762855988813333740863609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483995644653665341363196857677529246691083 rfl
  have hInt18 : (798517962005718666762855988813333740863609 : Int) * 1099511627776 ≤ (810405370843 : Int) * 1083383471781028516912291215757005938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 599387827127363175549094358079476691590166 rfl
  have hBridge19 : (rup (q11EdgeS004G024082P07LogArgument / pow2z q11EdgeS004G024082P07LogK)) = N3.frac (810405370843) 1099511627776 := root129_rup_cert (810405370843 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G024082P07LogUp = N3.frac (810405370843) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (810405370843 : Int) * 1099511627776 = (810405370843 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G024082P07LogArgument / pow2z q11EdgeS004G024082P07LogK)) = q11EdgeS004G024082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G024082P07LogY_exact : logCoordinate q11EdgeS004G024082P07LogDown = q11EdgeS004G024082P07LogY := by
  have hBridge1 : q11EdgeS004G024082P07LogDown = N3.frac (405202685421) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((405202685421 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-144553128467 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G024082P07LogDown - (1 : Rat)) = N3.frac (-144553128467) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((405202685421 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (954958499309 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G024082P07LogDown + (1 : Rat)) = N3.frac (954958499309) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-144553128467 : Int) * 549755813888 * (954958499309 : Int) = (-144553128467 : Int) * 549755813888 * (954958499309 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G024082P07LogDown - (1 : Rat)) / (q11EdgeS004G024082P07LogDown + (1 : Rat))) = N3.frac (-144553128467) (954958499309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G024082P07LogDown = ((q11EdgeS004G024082P07LogDown - (1 : Rat)) / (q11EdgeS004G024082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G024082P07LogDown = N3.frac (-144553128467) (954958499309) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt23 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-144553128467 : Int) * 954958499309 = (-144553128467 : Int) * 954958499309 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G024082P07LogDown = q11EdgeS004G024082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G024082P07LogH0 : Rat := ((200219314455860204669059386955784637280864623813116069150754367165559938869412220901176398722009777548897823485447198509028 : Rat) / 198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315)
def q11EdgeS004G024082P07LogH1 : Rat := ((73636544169033823004821031928395296640845499967239176818787321510151857459711573964271284296795817 : Rat) / 217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115)
def q11EdgeS004G024082P07LogH2 : Rat := ((48576348688462860939969583261475916876945446540481481516627583746063032608 : Rat) / 238900766988314789034019095655966223089324410496935370213345592302985826915)
def q11EdgeS004G024082P07LogH3 : Rat := ((7620695514807801405047437862576017100377423307005 : Rat) / 52393636532084508036630862810237116045945168637743)
def q11EdgeS004G024082P07LogH4 : Rat := ((929042141088531267289372 : Rat) / 8207511618622476181297329)
def q11EdgeS004G024082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P07LogP1 : Rat := ((20895606949597005770089 : Rat) / 911945735402497353477481)
def q11EdgeS004G024082P07LogP2 : Rat := ((436626389792046684437486025386441559927067921 : Rat) / 831645024318801714867156552543446286443574105361)
def q11EdgeS004G024082P07LogP3 : Rat := ((9123573424916141838343323867565359186359448730546236655852413214969 : Rat) / 758415133296237425504822525891956263775633049196620222899509816834875641)
def q11EdgeS004G024082P07LogP4 : Rat := ((190642604262836289118061989333303183339701274016403584385569476565473677239712608147262241 : Rat) / 691633446474220295725509669305743083130478080786782245672768771279970146989174265438811528940321)
def q11EdgeS004G024082P07LogP5 : Rat := ((3983592926523793720114456238673997523498050939585149391856990877758131224862505165074400155844911698705236909449 : Rat) / 630732171973896617919699955048984853161368955352343407532427502372797974541430274300377064535333746781286265120266411401)
def q11EdgeS004G024082P07LogP6 : Rat := ((83239592039836058434686623519851498273605724276887459583967644726386109228225085690657584717696602189776475790911533266443786605670961 : Rat) / 575193514412749582015391748501213182402463328566264015812601149034970106841139339665261996816799731359364336492941900333936129134601447935160881)
theorem q11EdgeS004G024082P07LogH6_exact : hsum (q11EdgeS004G024082P07LogY ^ 2) 6 0 = q11EdgeS004G024082P07LogH6 := by
  have hBridge1 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt2 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge6 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge8 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G024082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G024082P07LogH5_exact : hsum (q11EdgeS004G024082P07LogY ^ 2) 5 1 = q11EdgeS004G024082P07LogH5 := by
  have hBridge1 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt2 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge6 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge8 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20895606949597005770089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 911945735402497353477481 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH6)) = q11EdgeS004G024082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P07LogY ^ 2) 5 0 q11EdgeS004G024082P07LogH6 q11EdgeS004G024082P07LogH5 q11EdgeS004G024082P07LogH6_exact hBridge32
theorem q11EdgeS004G024082P07LogH4_exact : hsum (q11EdgeS004G024082P07LogY ^ 2) 4 2 = q11EdgeS004G024082P07LogH4 := by
  have hBridge1 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt2 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge6 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge8 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P07LogH4 = N3.frac (929042141088531267289372) (8207511618622476181297329) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20895606949597005770089 : Int) * (1 : Int) * (911945735402497353477481 : Int) = (1899600631781545979099 : Int) * 911945735402497353477481 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH5) = N3.frac (1899600631781545979099) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8207511618622476181297329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 911945735402497353477481 + (1899600631781545979099 : Int) * 9) * (8207511618622476181297329 : Int) = (929042141088531267289372 : Int) * 9 * 911945735402497353477481 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH5)) = N3.frac (929042141088531267289372) (8207511618622476181297329) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8207511618622476181297329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8207511618622476181297329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (929042141088531267289372 : Int) * 8207511618622476181297329 = (929042141088531267289372 : Int) * 8207511618622476181297329 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH5)) = q11EdgeS004G024082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P07LogY ^ 2) 4 1 q11EdgeS004G024082P07LogH5 q11EdgeS004G024082P07LogH4 q11EdgeS004G024082P07LogH5_exact hBridge32
theorem q11EdgeS004G024082P07LogH3_exact : hsum (q11EdgeS004G024082P07LogY ^ 2) 3 3 = q11EdgeS004G024082P07LogH3 := by
  have hBridge1 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt2 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge6 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge8 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P07LogH3 = N3.frac (7620695514807801405047437862576017100377423307005) (52393636532084508036630862810237116045945168637743) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P07LogH4 = N3.frac (929042141088531267289372) (8207511618622476181297329) := rfl
  have hInt19 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8207511618622476181297329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7484805218869215433804408972891016577992166948249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20895606949597005770089 : Int) * (929042141088531267289372 : Int) * (7484805218869215433804408972891016577992166948249 : Int) = (19412899419797995891861269955000074626465194108 : Int) * 911945735402497353477481 * 8207511618622476181297329 := rfl
  have hBridge23 : ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH4) = N3.frac (19412899419797995891861269955000074626465194108) (7484805218869215433804408972891016577992166948249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7484805218869215433804408972891016577992166948249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52393636532084508036630862810237116045945168637743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7484805218869215433804408972891016577992166948249 + (19412899419797995891861269955000074626465194108 : Int) * 7) * (52393636532084508036630862810237116045945168637743 : Int) = (7620695514807801405047437862576017100377423307005 : Int) * 7 * 7484805218869215433804408972891016577992166948249 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH4)) = N3.frac (7620695514807801405047437862576017100377423307005) (52393636532084508036630862810237116045945168637743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52393636532084508036630862810237116045945168637743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52393636532084508036630862810237116045945168637743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7620695514807801405047437862576017100377423307005 : Int) * 52393636532084508036630862810237116045945168637743 = (7620695514807801405047437862576017100377423307005 : Int) * 52393636532084508036630862810237116045945168637743 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH4)) = q11EdgeS004G024082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P07LogY ^ 2) 3 2 q11EdgeS004G024082P07LogH4 q11EdgeS004G024082P07LogH3 q11EdgeS004G024082P07LogH4_exact hBridge32
theorem q11EdgeS004G024082P07LogH2_exact : hsum (q11EdgeS004G024082P07LogY ^ 2) 2 4 = q11EdgeS004G024082P07LogH2 := by
  have hBridge1 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt2 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge6 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge8 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P07LogH2 = N3.frac (48576348688462860939969583261475916876945446540481481516627583746063032608) (238900766988314789034019095655966223089324410496935370213345592302985826915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P07LogH3 = N3.frac (7620695514807801405047437862576017100377423307005) (52393636532084508036630862810237116045945168637743) := rfl
  have hInt19 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52393636532084508036630862810237116045945168637743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47780153397662957806803819131193244617864882099387074042669118460597165383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20895606949597005770089 : Int) * (7620695514807801405047437862576017100377423307005 : Int) * (47780153397662957806803819131193244617864882099387074042669118460597165383 : Int) = (159239058159980626633152826056534451816112888218881494791693057093173445 : Int) * 911945735402497353477481 * 52393636532084508036630862810237116045945168637743 := rfl
  have hBridge23 : ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH3) = N3.frac (159239058159980626633152826056534451816112888218881494791693057093173445) (47780153397662957806803819131193244617864882099387074042669118460597165383) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47780153397662957806803819131193244617864882099387074042669118460597165383 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (238900766988314789034019095655966223089324410496935370213345592302985826915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47780153397662957806803819131193244617864882099387074042669118460597165383 + (159239058159980626633152826056534451816112888218881494791693057093173445 : Int) * 5) * (238900766988314789034019095655966223089324410496935370213345592302985826915 : Int) = (48576348688462860939969583261475916876945446540481481516627583746063032608 : Int) * 5 * 47780153397662957806803819131193244617864882099387074042669118460597165383 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH3)) = N3.frac (48576348688462860939969583261475916876945446540481481516627583746063032608) (238900766988314789034019095655966223089324410496935370213345592302985826915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (238900766988314789034019095655966223089324410496935370213345592302985826915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238900766988314789034019095655966223089324410496935370213345592302985826915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48576348688462860939969583261475916876945446540481481516627583746063032608 : Int) * 238900766988314789034019095655966223089324410496935370213345592302985826915 = (48576348688462860939969583261475916876945446540481481516627583746063032608 : Int) * 238900766988314789034019095655966223089324410496935370213345592302985826915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH3)) = q11EdgeS004G024082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P07LogY ^ 2) 2 3 q11EdgeS004G024082P07LogH3 q11EdgeS004G024082P07LogH2 q11EdgeS004G024082P07LogH3_exact hBridge32
theorem q11EdgeS004G024082P07LogH1_exact : hsum (q11EdgeS004G024082P07LogY ^ 2) 1 5 = q11EdgeS004G024082P07LogH1 := by
  have hBridge1 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt2 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge6 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge8 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P07LogH1 = N3.frac (73636544169033823004821031928395296640845499967239176818787321510151857459711573964271284296795817) (217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P07LogH2 = N3.frac (48576348688462860939969583261475916876945446540481481516627583746063032608) (238900766988314789034019095655966223089324410496935370213345592302985826915) := rfl
  have hInt19 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (238900766988314789034019095655966223089324410496935370213345592302985826915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20895606949597005770089 : Int) * (48576348688462860939969583261475916876945446540481481516627583746063032608 : Int) * (217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115 : Int) = (1015032289240691953642516651292272912145301484627041023146600525754992025848276093196073758062112 : Int) * 911945735402497353477481 * 238900766988314789034019095655966223089324410496935370213345592302985826915 := rfl
  have hBridge23 : ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH2) = N3.frac (1015032289240691953642516651292272912145301484627041023146600525754992025848276093196073758062112) (217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115 + (1015032289240691953642516651292272912145301484627041023146600525754992025848276093196073758062112 : Int) * 3) * (217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115 : Int) = (73636544169033823004821031928395296640845499967239176818787321510151857459711573964271284296795817 : Int) * 3 * 217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH2)) = N3.frac (73636544169033823004821031928395296640845499967239176818787321510151857459711573964271284296795817) (217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73636544169033823004821031928395296640845499967239176818787321510151857459711573964271284296795817 : Int) * 217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115 = (73636544169033823004821031928395296640845499967239176818787321510151857459711573964271284296795817 : Int) * 217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH2)) = q11EdgeS004G024082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P07LogY ^ 2) 1 4 q11EdgeS004G024082P07LogH2 q11EdgeS004G024082P07LogH1 q11EdgeS004G024082P07LogH2_exact hBridge32
theorem q11EdgeS004G024082P07LogH0_exact : hsum (q11EdgeS004G024082P07LogY ^ 2) 0 6 = q11EdgeS004G024082P07LogH0 := by
  have hBridge1 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt2 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge6 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge8 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G024082P07LogH0 = N3.frac (200219314455860204669059386955784637280864623813116069150754367165559938869412220901176398722009777548897823485447198509028) (198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G024082P07LogH1 = N3.frac (73636544169033823004821031928395296640845499967239176818787321510151857459711573964271284296795817) (217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115) := rfl
  have hInt19 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20895606949597005770089 : Int) * (73636544169033823004821031928395296640845499967239176818787321510151857459711573964271284296795817 : Int) * (198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315 : Int) = (1538680284082770024353901115354408535033402877127895778039703918128576888861684496557623393379647312792649972563278917713 : Int) * 911945735402497353477481 * 217864535639379393153535545831309071186100595447836407386922162953190596301589893613225631616201115 := rfl
  have hBridge23 : ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH1) = N3.frac (1538680284082770024353901115354408535033402877127895778039703918128576888861684496557623393379647312792649972563278917713) (198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315 + (1538680284082770024353901115354408535033402877127895778039703918128576888861684496557623393379647312792649972563278917713 : Int) * 1) * (198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315 : Int) = (200219314455860204669059386955784637280864623813116069150754367165559938869412220901176398722009777548897823485447198509028 : Int) * 1 * 198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH1)) = N3.frac (200219314455860204669059386955784637280864623813116069150754367165559938869412220901176398722009777548897823485447198509028) (198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200219314455860204669059386955784637280864623813116069150754367165559938869412220901176398722009777548897823485447198509028 : Int) * 198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315 = (200219314455860204669059386955784637280864623813116069150754367165559938869412220901176398722009777548897823485447198509028 : Int) * 198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G024082P07LogY ^ 2) * q11EdgeS004G024082P07LogH1)) = q11EdgeS004G024082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G024082P07LogY ^ 2) 0 5 q11EdgeS004G024082P07LogH1 q11EdgeS004G024082P07LogH0 q11EdgeS004G024082P07LogH1_exact hBridge32
theorem q11EdgeS004G024082P07LogP0_exact : (q11EdgeS004G024082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P07LogP0 := by
  have hBridge1 : q11EdgeS004G024082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G024082P07LogP1_exact : (q11EdgeS004G024082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P07LogP1 := by
  have hBridge1 : q11EdgeS004G024082P07LogP1 = N3.frac (20895606949597005770089) (911945735402497353477481) := rfl
  have hBridge2 : q11EdgeS004G024082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt4 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge8 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge10 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20895606949597005770089 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 1 * 911945735402497353477481 := rfl
  have hBridge15 : (q11EdgeS004G024082P07LogP0 * (q11EdgeS004G024082P07LogY ^ 2)) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20895606949597005770089 : Int) * 911945735402497353477481 = (20895606949597005770089 : Int) * 911945735402497353477481 := rfl
  have hBridge19 : (q11EdgeS004G024082P07LogP0 * (q11EdgeS004G024082P07LogY ^ 2)) = q11EdgeS004G024082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P07LogY ^ 2) 0 q11EdgeS004G024082P07LogP0 q11EdgeS004G024082P07LogP1 q11EdgeS004G024082P07LogP0_exact hBridge19
theorem q11EdgeS004G024082P07LogP2_exact : (q11EdgeS004G024082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P07LogP2 := by
  have hBridge1 : q11EdgeS004G024082P07LogP2 = N3.frac (436626389792046684437486025386441559927067921) (831645024318801714867156552543446286443574105361) := rfl
  have hBridge2 : q11EdgeS004G024082P07LogP1 = N3.frac (20895606949597005770089) (911945735402497353477481) := rfl
  have hBridge3 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt4 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge8 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge10 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge9.trans hBridge8
  have hInt11 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (831645024318801714867156552543446286443574105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20895606949597005770089 : Int) * (20895606949597005770089 : Int) * (831645024318801714867156552543446286443574105361 : Int) = (436626389792046684437486025386441559927067921 : Int) * 911945735402497353477481 * 911945735402497353477481 := rfl
  have hBridge15 : (q11EdgeS004G024082P07LogP1 * (q11EdgeS004G024082P07LogY ^ 2)) = N3.frac (436626389792046684437486025386441559927067921) (831645024318801714867156552543446286443574105361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (831645024318801714867156552543446286443574105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (831645024318801714867156552543446286443574105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (436626389792046684437486025386441559927067921 : Int) * 831645024318801714867156552543446286443574105361 = (436626389792046684437486025386441559927067921 : Int) * 831645024318801714867156552543446286443574105361 := rfl
  have hBridge19 : (q11EdgeS004G024082P07LogP1 * (q11EdgeS004G024082P07LogY ^ 2)) = q11EdgeS004G024082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P07LogY ^ 2) 1 q11EdgeS004G024082P07LogP1 q11EdgeS004G024082P07LogP2 q11EdgeS004G024082P07LogP1_exact hBridge19
theorem q11EdgeS004G024082P07LogP3_exact : (q11EdgeS004G024082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P07LogP3 := by
  have hBridge1 : q11EdgeS004G024082P07LogP3 = N3.frac (9123573424916141838343323867565359186359448730546236655852413214969) (758415133296237425504822525891956263775633049196620222899509816834875641) := rfl
  have hBridge2 : q11EdgeS004G024082P07LogP2 = N3.frac (436626389792046684437486025386441559927067921) (831645024318801714867156552543446286443574105361) := rfl
  have hBridge3 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt4 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge8 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge10 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge9.trans hBridge8
  have hInt11 : (831645024318801714867156552543446286443574105361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (758415133296237425504822525891956263775633049196620222899509816834875641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (436626389792046684437486025386441559927067921 : Int) * (20895606949597005770089 : Int) * (758415133296237425504822525891956263775633049196620222899509816834875641 : Int) = (9123573424916141838343323867565359186359448730546236655852413214969 : Int) * 831645024318801714867156552543446286443574105361 * 911945735402497353477481 := rfl
  have hBridge15 : (q11EdgeS004G024082P07LogP2 * (q11EdgeS004G024082P07LogY ^ 2)) = N3.frac (9123573424916141838343323867565359186359448730546236655852413214969) (758415133296237425504822525891956263775633049196620222899509816834875641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (758415133296237425504822525891956263775633049196620222899509816834875641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (758415133296237425504822525891956263775633049196620222899509816834875641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9123573424916141838343323867565359186359448730546236655852413214969 : Int) * 758415133296237425504822525891956263775633049196620222899509816834875641 = (9123573424916141838343323867565359186359448730546236655852413214969 : Int) * 758415133296237425504822525891956263775633049196620222899509816834875641 := rfl
  have hBridge19 : (q11EdgeS004G024082P07LogP2 * (q11EdgeS004G024082P07LogY ^ 2)) = q11EdgeS004G024082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P07LogY ^ 2) 2 q11EdgeS004G024082P07LogP2 q11EdgeS004G024082P07LogP3 q11EdgeS004G024082P07LogP2_exact hBridge19
theorem q11EdgeS004G024082P07LogP4_exact : (q11EdgeS004G024082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P07LogP4 := by
  have hBridge1 : q11EdgeS004G024082P07LogP4 = N3.frac (190642604262836289118061989333303183339701274016403584385569476565473677239712608147262241) (691633446474220295725509669305743083130478080786782245672768771279970146989174265438811528940321) := rfl
  have hBridge2 : q11EdgeS004G024082P07LogP3 = N3.frac (9123573424916141838343323867565359186359448730546236655852413214969) (758415133296237425504822525891956263775633049196620222899509816834875641) := rfl
  have hBridge3 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt4 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge8 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge10 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge9.trans hBridge8
  have hInt11 : (758415133296237425504822525891956263775633049196620222899509816834875641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (691633446474220295725509669305743083130478080786782245672768771279970146989174265438811528940321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9123573424916141838343323867565359186359448730546236655852413214969 : Int) * (20895606949597005770089 : Int) * (691633446474220295725509669305743083130478080786782245672768771279970146989174265438811528940321 : Int) = (190642604262836289118061989333303183339701274016403584385569476565473677239712608147262241 : Int) * 758415133296237425504822525891956263775633049196620222899509816834875641 * 911945735402497353477481 := rfl
  have hBridge15 : (q11EdgeS004G024082P07LogP3 * (q11EdgeS004G024082P07LogY ^ 2)) = N3.frac (190642604262836289118061989333303183339701274016403584385569476565473677239712608147262241) (691633446474220295725509669305743083130478080786782245672768771279970146989174265438811528940321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (691633446474220295725509669305743083130478080786782245672768771279970146989174265438811528940321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (691633446474220295725509669305743083130478080786782245672768771279970146989174265438811528940321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (190642604262836289118061989333303183339701274016403584385569476565473677239712608147262241 : Int) * 691633446474220295725509669305743083130478080786782245672768771279970146989174265438811528940321 = (190642604262836289118061989333303183339701274016403584385569476565473677239712608147262241 : Int) * 691633446474220295725509669305743083130478080786782245672768771279970146989174265438811528940321 := rfl
  have hBridge19 : (q11EdgeS004G024082P07LogP3 * (q11EdgeS004G024082P07LogY ^ 2)) = q11EdgeS004G024082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P07LogY ^ 2) 3 q11EdgeS004G024082P07LogP3 q11EdgeS004G024082P07LogP4 q11EdgeS004G024082P07LogP3_exact hBridge19
theorem q11EdgeS004G024082P07LogP5_exact : (q11EdgeS004G024082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P07LogP5 := by
  have hBridge1 : q11EdgeS004G024082P07LogP5 = N3.frac (3983592926523793720114456238673997523498050939585149391856990877758131224862505165074400155844911698705236909449) (630732171973896617919699955048984853161368955352343407532427502372797974541430274300377064535333746781286265120266411401) := rfl
  have hBridge2 : q11EdgeS004G024082P07LogP4 = N3.frac (190642604262836289118061989333303183339701274016403584385569476565473677239712608147262241) (691633446474220295725509669305743083130478080786782245672768771279970146989174265438811528940321) := rfl
  have hBridge3 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt4 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge8 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge10 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge9.trans hBridge8
  have hInt11 : (691633446474220295725509669305743083130478080786782245672768771279970146989174265438811528940321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (630732171973896617919699955048984853161368955352343407532427502372797974541430274300377064535333746781286265120266411401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (190642604262836289118061989333303183339701274016403584385569476565473677239712608147262241 : Int) * (20895606949597005770089 : Int) * (630732171973896617919699955048984853161368955352343407532427502372797974541430274300377064535333746781286265120266411401 : Int) = (3983592926523793720114456238673997523498050939585149391856990877758131224862505165074400155844911698705236909449 : Int) * 691633446474220295725509669305743083130478080786782245672768771279970146989174265438811528940321 * 911945735402497353477481 := rfl
  have hBridge15 : (q11EdgeS004G024082P07LogP4 * (q11EdgeS004G024082P07LogY ^ 2)) = N3.frac (3983592926523793720114456238673997523498050939585149391856990877758131224862505165074400155844911698705236909449) (630732171973896617919699955048984853161368955352343407532427502372797974541430274300377064535333746781286265120266411401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (630732171973896617919699955048984853161368955352343407532427502372797974541430274300377064535333746781286265120266411401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (630732171973896617919699955048984853161368955352343407532427502372797974541430274300377064535333746781286265120266411401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3983592926523793720114456238673997523498050939585149391856990877758131224862505165074400155844911698705236909449 : Int) * 630732171973896617919699955048984853161368955352343407532427502372797974541430274300377064535333746781286265120266411401 = (3983592926523793720114456238673997523498050939585149391856990877758131224862505165074400155844911698705236909449 : Int) * 630732171973896617919699955048984853161368955352343407532427502372797974541430274300377064535333746781286265120266411401 := rfl
  have hBridge19 : (q11EdgeS004G024082P07LogP4 * (q11EdgeS004G024082P07LogY ^ 2)) = q11EdgeS004G024082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P07LogY ^ 2) 4 q11EdgeS004G024082P07LogP4 q11EdgeS004G024082P07LogP5 q11EdgeS004G024082P07LogP4_exact hBridge19
theorem q11EdgeS004G024082P07LogP6_exact : (q11EdgeS004G024082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P07LogP6 := by
  have hBridge1 : q11EdgeS004G024082P07LogP6 = N3.frac (83239592039836058434686623519851498273605724276887459583967644726386109228225085690657584717696602189776475790911533266443786605670961) (575193514412749582015391748501213182402463328566264015812601149034970106841139339665261996816799731359364336492941900333936129134601447935160881) := rfl
  have hBridge2 : q11EdgeS004G024082P07LogP5 = N3.frac (3983592926523793720114456238673997523498050939585149391856990877758131224862505165074400155844911698705236909449) (630732171973896617919699955048984853161368955352343407532427502372797974541430274300377064535333746781286265120266411401) := rfl
  have hBridge3 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hInt4 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge8 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge10 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge9.trans hBridge8
  have hInt11 : (630732171973896617919699955048984853161368955352343407532427502372797974541430274300377064535333746781286265120266411401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (575193514412749582015391748501213182402463328566264015812601149034970106841139339665261996816799731359364336492941900333936129134601447935160881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3983592926523793720114456238673997523498050939585149391856990877758131224862505165074400155844911698705236909449 : Int) * (20895606949597005770089 : Int) * (575193514412749582015391748501213182402463328566264015812601149034970106841139339665261996816799731359364336492941900333936129134601447935160881 : Int) = (83239592039836058434686623519851498273605724276887459583967644726386109228225085690657584717696602189776475790911533266443786605670961 : Int) * 630732171973896617919699955048984853161368955352343407532427502372797974541430274300377064535333746781286265120266411401 * 911945735402497353477481 := rfl
  have hBridge15 : (q11EdgeS004G024082P07LogP5 * (q11EdgeS004G024082P07LogY ^ 2)) = N3.frac (83239592039836058434686623519851498273605724276887459583967644726386109228225085690657584717696602189776475790911533266443786605670961) (575193514412749582015391748501213182402463328566264015812601149034970106841139339665261996816799731359364336492941900333936129134601447935160881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (575193514412749582015391748501213182402463328566264015812601149034970106841139339665261996816799731359364336492941900333936129134601447935160881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (575193514412749582015391748501213182402463328566264015812601149034970106841139339665261996816799731359364336492941900333936129134601447935160881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83239592039836058434686623519851498273605724276887459583967644726386109228225085690657584717696602189776475790911533266443786605670961 : Int) * 575193514412749582015391748501213182402463328566264015812601149034970106841139339665261996816799731359364336492941900333936129134601447935160881 = (83239592039836058434686623519851498273605724276887459583967644726386109228225085690657584717696602189776475790911533266443786605670961 : Int) * 575193514412749582015391748501213182402463328566264015812601149034970106841139339665261996816799731359364336492941900333936129134601447935160881 := rfl
  have hBridge19 : (q11EdgeS004G024082P07LogP5 * (q11EdgeS004G024082P07LogY ^ 2)) = q11EdgeS004G024082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P07LogY ^ 2) 5 q11EdgeS004G024082P07LogP5 q11EdgeS004G024082P07LogP6 q11EdgeS004G024082P07LogP5_exact hBridge19
def q11EdgeS004G024082P07LogPositive : QI := ⟨((426676895005 : Rat) / 1099511627776), ((426676895105 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082P07LogPositive_exact : logPos q11EdgeS004G024082P07LogArgument q11EdgeS004G024082P07LogK = q11EdgeS004G024082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G024082P07LogArgument q11EdgeS004G024082P07LogK q11EdgeS004G024082P07LogDown q11EdgeS004G024082P07LogUp q11EdgeS004G024082P07LogY q11EdgeS004G024082P07LogH0 q11EdgeS004G024082P07LogP6 q11EdgeS004G024082P07LogPositive
    q11EdgeS004G024082P07LogDown_exact q11EdgeS004G024082P07LogUp_exact q11EdgeS004G024082P07LogY_exact q11EdgeS004G024082P07LogH0_exact q11EdgeS004G024082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P07LogDown = N3.frac (405202685421) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G024082P07LogUp = N3.frac (810405370843) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G024082P07LogY = N3.frac (-144553128467) (954958499309) := rfl
  have hBridge7 : q11EdgeS004G024082P07LogH0 = N3.frac (200219314455860204669059386955784637280864623813116069150754367165559938869412220901176398722009777548897823485447198509028) (198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315) := rfl
  have hBridge8 : q11EdgeS004G024082P07LogP6 = N3.frac (83239592039836058434686623519851498273605724276887459583967644726386109228225085690657584717696602189776475790911533266443786605670961) (575193514412749582015391748501213182402463328566264015812601149034970106841139339665261996816799731359364336492941900333936129134601447935160881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (405202685421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405202685420 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G024082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (954958499309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 954958499308 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-144553128467 : Int) * 1 < (0 : Int) * 954958499309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144553128466 rfl
  have hBridge16 : q11EdgeS004G024082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G024082P07LogY) = N3.frac (144553128467) (954958499309) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-144553128467) (954958499309))
  have hInt18 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-144553128467 : Int) * (200219314455860204669059386955784637280864623813116069150754367165559938869412220901176398722009777548897823485447198509028 : Int) * (189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335 : Int) = (-28942328284112630366519454782671800721645821526892994543531051626844472501378811504707534475891093994455919452548538591020775343300076 : Int) * 954958499309 * 198680634171777434644705485840430228745831220935988173372714663247431361980550536404618775328630130236105173512883919591315 := rfl
  have hBridge22 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogH0) = N3.frac (-28942328284112630366519454782671800721645821526892994543531051626844472501378811504707534475891093994455919452548538591020775343300076) (189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-28942328284112630366519454782671800721645821526892994543531051626844472501378811504707534475891093994455919452548538591020775343300076 : Int) * (189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335 : Int) = (-57884656568225260733038909565343601443291643053785989087062103253688945002757623009415068951782187988911838905097077182041550686600152 : Int) * 1 * 189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogH0)) = N3.frac (-57884656568225260733038909565343601443291643053785989087062103253688945002757623009415068951782187988911838905097077182041550686600152) (189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (575193514412749582015391748501213182402463328566264015812601149034970106841139339665261996816799731359364336492941900333936129134601447935160881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549285935335869003257835519888460090632944467512544475105089439454204106790689818270501814878479806458932913361474301213422291843435431585979731655242331229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144553128467 : Int) * (83239592039836058434686623519851498273605724276887459583967644726386109228225085690657584717696602189776475790911533266443786605670961 : Int) * (549285935335869003257835519888460090632944467512544475105089439454204106790689818270501814878479806458932913361474301213422291843435431585979731655242331229 : Int) = (12032543441675092336528174418551557354706956976703493624142545321704706311911915034233709265405132864668152419018150299296192825443488296164346787 : Int) * 954958499309 * 575193514412749582015391748501213182402463328566264015812601149034970106841139339665261996816799731359364336492941900333936129134601447935160881 := rfl
  have hBridge32 : ((-q11EdgeS004G024082P07LogY) * q11EdgeS004G024082P07LogP6) = N3.frac (12032543441675092336528174418551557354706956976703493624142545321704706311911915034233709265405132864668152419018150299296192825443488296164346787) (549285935335869003257835519888460090632944467512544475105089439454204106790689818270501814878479806458932913361474301213422291843435431585979731655242331229) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (954958499309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-144553128467 : Int) * (-144553128467 : Int) * (911945735402497353477481 : Int) = (20895606949597005770089 : Int) * 954958499309 * 954958499309 := rfl
  have hBridge37 : (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) = N3.frac (20895606949597005770089) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G024082P07LogY ^ 2) = (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogY) := pow_two q11EdgeS004G024082P07LogY
  have hBridge39 : (q11EdgeS004G024082P07LogY ^ 2) = N3.frac (20895606949597005770089) (911945735402497353477481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 911945735402497353477481 - (20895606949597005770089 : Int) * 1) * (911945735402497353477481 : Int) = (891050128452900347707392 : Int) * 1 * 911945735402497353477481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G024082P07LogY ^ 2)) = N3.frac (891050128452900347707392) (911945735402497353477481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (549285935335869003257835519888460090632944467512544475105089439454204106790689818270501814878479806458932913361474301213422291843435431585979731655242331229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (911945735402497353477481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (536700029659524914494257194269720799525369478247616046068173946689780309179774101658779662458292168618361533784296654249276408480531241089093482120455651328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (891050128452900347707392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (12032543441675092336528174418551557354706956976703493624142545321704706311911915034233709265405132864668152419018150299296192825443488296164346787 : Int) * 911945735402497353477481 * (536700029659524914494257194269720799525369478247616046068173946689780309179774101658779662458292168618361533784296654249276408480531241089093482120455651328 : Int) = (12032543441675092336528174418551557354706956976703493624142545321704706311911915034233709265405132864668152419018150299296192825443488296164346787 : Int) * 549285935335869003257835519888460090632944467512544475105089439454204106790689818270501814878479806458932913361474301213422291843435431585979731655242331229 * (891050128452900347707392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G024082P07LogY) * q11EdgeS004G024082P07LogP6) / ((1 : Rat) - (q11EdgeS004G024082P07LogY ^ 2))) = N3.frac (12032543441675092336528174418551557354706956976703493624142545321704706311911915034233709265405132864668152419018150299296192825443488296164346787) (536700029659524914494257194269720799525369478247616046068173946689780309179774101658779662458292168618361533784296654249276408480531241089093482120455651328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (536700029659524914494257194269720799525369478247616046068173946689780309179774101658779662458292168618361533784296654249276408480531241089093482120455651328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (268350014829762457247128597134860399762684739123808023034086973344890154589887050829389831229146084309180766892148327124638204240265620544546741060227825664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (12032543441675092336528174418551557354706956976703493624142545321704706311911915034233709265405132864668152419018150299296192825443488296164346787 : Int) * (268350014829762457247128597134860399762684739123808023034086973344890154589887050829389831229146084309180766892148327124638204240265620544546741060227825664 : Int) = (12032543441675092336528174418551557354706956976703493624142545321704706311911915034233709265405132864668152419018150299296192825443488296164346787 : Int) * 1 * 536700029659524914494257194269720799525369478247616046068173946689780309179774101658779662458292168618361533784296654249276408480531241089093482120455651328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G024082P07LogY) * q11EdgeS004G024082P07LogP6) / ((1 : Rat) - (q11EdgeS004G024082P07LogY ^ 2)))) = N3.frac (12032543441675092336528174418551557354706956976703493624142545321704706311911915034233709265405132864668152419018150299296192825443488296164346787) (268350014829762457247128597134860399762684739123808023034086973344890154589887050829389831229146084309180766892148327124638204240265620544546741060227825664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G024082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G024082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G024082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G024082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((810405370843 : Int) * 549755813888 - (405202685421 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G024082P07LogUp - q11EdgeS004G024082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (810405370842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (405202685421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (810405370842 : Int) = (1 : Int) * 1099511627776 * (405202685421 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G024082P07LogUp - q11EdgeS004G024082P07LogDown) / q11EdgeS004G024082P07LogDown) = N3.frac (1) (810405370842) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (268350014829762457247128597134860399762684739123808023034086973344890154589887050829389831229146084309180766892148327124638204240265620544546741060227825664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-57884656568225260733038909565343601443291643053785989087062103253688945002757623009415068951782187988911838905097077182041550686600152 : Int) * 268350014829762457247128597134860399762684739123808023034086973344890154589887050829389831229146084309180766892148327124638204240265620544546741060227825664 - (12032543441675092336528174418551557354706956976703493624142545321704706311911915034233709265405132864668152419018150299296192825443488296164346787 : Int) * 189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335) * (28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720 : Int) = (-8596355113024940460655865851410231743470846833502621038231544552621828772664448813110987077905261787335402334396596002974054600059497816797814556821956199899 : Int) * 189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335 * 268350014829762457247128597134860399762684739123808023034086973344890154589887050829389831229146084309180766892148327124638204240265620544546741060227825664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P07LogY) * q11EdgeS004G024082P07LogP6) / ((1 : Rat) - (q11EdgeS004G024082P07LogY ^ 2))))) = N3.frac (-8596355113024940460655865851410231743470846833502621038231544552621828772664448813110987077905261787335402334396596002974054600059497816797814556821956199899) (28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G024082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2687144427978997994513368863979372212894620667266830674989617557641359923547567399700730541139634976622007419936711726006222862742222800939312726147072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8596355113024940460655865851410231743470846833502621038231544552621828772664448813110987077905261787335402334396596002974054600059497816797814556821956199899 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720) * (2687144427978997994513368863979372212894620667266830674989617557641359923547567399700730541139634976622007419936711726006222862742222800939312726147072000000000000000000000 : Int) = (1042774275411066272353155620445230634873103915773771403758806655602933095353748488244443834080651871510581135360704601140954680470724905847207425064657647095752237259280149 : Int) * 28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P07LogY) * q11EdgeS004G024082P07LogP6) / ((1 : Rat) - (q11EdgeS004G024082P07LogY ^ 2))))) + ((q11EdgeS004G024082P07LogK : Rat) * L2.lo)) = N3.frac (1042774275411066272353155620445230634873103915773771403758806655602933095353748488244443834080651871510581135360704601140954680470724905847207425064657647095752237259280149) (2687144427978997994513368863979372212894620667266830674989617557641359923547567399700730541139634976622007419936711726006222862742222800939312726147072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (268350014829762457247128597134860399762684739123808023034086973344890154589887050829389831229146084309180766892148327124638204240265620544546741060227825664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-57884656568225260733038909565343601443291643053785989087062103253688945002757623009415068951782187988911838905097077182041550686600152 : Int) * 268350014829762457247128597134860399762684739123808023034086973344890154589887050829389831229146084309180766892148327124638204240265620544546741060227825664 + (12032543441675092336528174418551557354706956976703493624142545321704706311911915034233709265405132864668152419018150299296192825443488296164346787 : Int) * 189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335) * (28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720 : Int) = (-8596355110498106337904096460739315115575019789014160073123810891551894255106460487609484920716182841600324432816283994980243037207297323454682014627443374629 : Int) * 189731760250441003109457776360456999882038575934830488394979707942226349985928498290589718104074062472992222346954683629639996989901335 * 268350014829762457247128597134860399762684739123808023034086973344890154589887050829389831229146084309180766892148327124638204240265620544546741060227825664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P07LogY) * q11EdgeS004G024082P07LogP6) / ((1 : Rat) - (q11EdgeS004G024082P07LogY ^ 2))))) = N3.frac (-8596355110498106337904096460739315115575019789014160073123810891551894255106460487609484920716182841600324432816283994980243037207297323454682014627443374629) (28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (810405370842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8596355110498106337904096460739315115575019789014160073123810891551894255106460487609484920716182841600324432816283994980243037207297323454682014627443374629 : Int) * 810405370842 + (1 : Int) * 28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720) * (28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720 : Int) = (-8596355110463337625145135100614192749377215214204234460688589149686928052388786092703073701074477252531061191315127195908561726001608561286141655114195794469 : Int) * 28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720 * 810405370842 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P07LogY) * q11EdgeS004G024082P07LogP6) / ((1 : Rat) - (q11EdgeS004G024082P07LogY ^ 2))))) + ((q11EdgeS004G024082P07LogUp - q11EdgeS004G024082P07LogDown) / q11EdgeS004G024082P07LogDown)) = N3.frac (-8596355110463337625145135100614192749377215214204234460688589149686928052388786092703073701074477252531061191315127195908561726001608561286141655114195794469) (28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G024082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2687144427978997994513368863979372212894620667266830674989617557641359923547567399700730541139634976622007419936711726006222862742222800939312726147072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8596355110463337625145135100614192749377215214204234460688589149686928052388786092703073701074477252531061191315127195908561726001608561286141655114195794469 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720) * (2687144427978997994513368863979372212894620667266830674989617557641359923547567399700730541139634976622007419936711726006222862742222800939312726147072000000000000000000000 : Int) = (1042774275655359755661843546008390963938863586221840682429884126434127072966648445196455595084405788741323310974158384740613346564700433597199787387749945182603110044020971 : Int) * 28176751557125058010948502699160341975081897607999842418579132201213466231938140337085932279060338852463980523675574348087011445227890157177407811323921694720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P07LogY) * q11EdgeS004G024082P07LogP6) / ((1 : Rat) - (q11EdgeS004G024082P07LogY ^ 2))))) + ((q11EdgeS004G024082P07LogUp - q11EdgeS004G024082P07LogDown) / q11EdgeS004G024082P07LogDown)) + ((q11EdgeS004G024082P07LogK : Rat) * L2.hi)) = N3.frac (1042774275655359755661843546008390963938863586221840682429884126434127072966648445196455595084405788741323310974158384740613346564700433597199787387749945182603110044020971) (2687144427978997994513368863979372212894620667266830674989617557641359923547567399700730541139634976622007419936711726006222862742222800939312726147072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2687144427978997994513368863979372212894620667266830674989617557641359923547567399700730541139634976622007419936711726006222862742222800939312726147072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (426676895005 : Int) * 2687144427978997994513368863979372212894620667266830674989617557641359923547567399700730541139634976622007419936711726006222862742222800939312726147072000000000000000000000 ≤ (1042774275411066272353155620445230634873103915773771403758806655602933095353748488244443834080651871510581135360704601140954680470724905847207425064657647095752237259280149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94696988744429321016037038015828057306446481707700690396534847501980327678167074191137747605974659499216044674427160118774726067224845640713674241341324144873588993818624 rfl
  have hInt115 : (1042774275411066272353155620445230634873103915773771403758806655602933095353748488244443834080651871510581135360704601140954680470724905847207425064657647095752237259280149 : Int) * 1099511627776 < ((426676895005 : Int)+1) * 2687144427978997994513368863979372212894620667266830674989617557641359923547567399700730541139634976622007419936711726006222862742222800939312726147072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2592447439234568673497331825963544155588174185559129984593082710139379595869400325509592793533660317122791375262284565887448136674997955298599051905730675855126411006181375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P07LogY) * q11EdgeS004G024082P07LogP6) / ((1 : Rat) - (q11EdgeS004G024082P07LogY ^ 2))))) + ((q11EdgeS004G024082P07LogK : Rat) * L2.lo))) = N3.frac (426676895005) 1099511627776 := root129_rdn_cert (426676895005 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2687144427978997994513368863979372212894620667266830674989617557641359923547567399700730541139634976622007419936711726006222862742222800939312726147072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((426676895105 : Int)-1) * 2687144427978997994513368863979372212894620667266830674989617557641359923547567399700730541139634976622007419936711726006222862742222800939312726147072000000000000000000000 < (1042774275655359755661843546008390963938863586221840682429884126434127072966648445196455595084405788741323310974158384740613346564700433597199787387749945182603110044020971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2670924106628175182939654414019199581108976290346011911831646683775082380615773362952563355691815671244702441946718960474603618089928622079539289043227081461552840490090495 rfl
  have hInt119 : (1042774275655359755661843546008390963938863586221840682429884126434127072966648445196455595084405788741323310974158384740613346564700433597199787387749945182603110044020971 : Int) * 1099511627776 ≤ (426676895105 : Int) * 2687144427978997994513368863979372212894620667266830674989617557641359923547567399700730541139634976622007419936711726006222862742222800939312726147072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16220321350822811573714449960172631785644376920818763157970873866277542931794036748167185447819305377304977989992765531619244652294178859773437103844918538447159509909504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P07LogY) * q11EdgeS004G024082P07LogP6) / ((1 : Rat) - (q11EdgeS004G024082P07LogY ^ 2))))) + ((q11EdgeS004G024082P07LogUp - q11EdgeS004G024082P07LogDown) / q11EdgeS004G024082P07LogDown)) + ((q11EdgeS004G024082P07LogK : Rat) * L2.hi))) = N3.frac (426676895105) 1099511627776 := root129_rup_cert (426676895105 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G024082P07LogPositive.lo = N3.frac (426676895005) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G024082P07LogPositive.hi = N3.frac (426676895105) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (426676895005 : Int) * 1099511627776 = (426676895005 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G024082P07LogY) * q11EdgeS004G024082P07LogP6) / ((1 : Rat) - (q11EdgeS004G024082P07LogY ^ 2))))) + ((q11EdgeS004G024082P07LogK : Rat) * L2.lo))) = q11EdgeS004G024082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (426676895105 : Int) * 1099511627776 = (426676895105 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G024082P07LogY * q11EdgeS004G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G024082P07LogY) * q11EdgeS004G024082P07LogP6) / ((1 : Rat) - (q11EdgeS004G024082P07LogY ^ 2))))) + ((q11EdgeS004G024082P07LogUp - q11EdgeS004G024082P07LogDown) / q11EdgeS004G024082P07LogDown)) + ((q11EdgeS004G024082P07LogK : Rat) * L2.hi))) = q11EdgeS004G024082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G024082P07LogValue : QI := ⟨((426676895005 : Rat) / 1099511627776), ((426676895105 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G024082P07LogValue_exact : logI q11EdgeS004G024082P07LogArgument = q11EdgeS004G024082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G024082P07LogArgument q11EdgeS004G024082P07LogK q11EdgeS004G024082P07LogPositive q11EdgeS004G024082P07LogValue q11EdgeS004G024082P07LogK_exact q11EdgeS004G024082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P07LogArgument = N3.frac (798517962005718666762855988813333740863609) (541691735890514258456145607878502969140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (541691735890514258456145607878502969140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 541691735890514258456145607878502969140624 rfl
  have hInt7 : (0 : Int) * 541691735890514258456145607878502969140625 < (798517962005718666762855988813333740863609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 798517962005718666762855988813333740863608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G024082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P07LogPositive.lo = N3.frac (426676895005) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G024082P07LogPositive.hi = N3.frac (426676895105) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G024082P07LogValue.lo = N3.frac (426676895005) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G024082P07LogValue.hi = N3.frac (426676895105) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (426676895005 : Int) * 1099511627776 = (426676895005 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G024082P07LogPositive.lo = q11EdgeS004G024082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (426676895105 : Int) * 1099511627776 = (426676895105 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G024082P07LogPositive.hi = q11EdgeS004G024082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G024082P07AtanMagnitude : Rat := ((659331494023856750603 : Rat) / 603158306743750000000)
def q11EdgeS004G024082P07AtanReduced : Rat := ((603158306743750000000 : Rat) / 659331494023856750603)
def q11EdgeS004G024082P07AtanRatio : Rat := ((434638744903429748191 : Rat) / 4446800896326677002412)
def q11EdgeS004G024082P07AtanDown : Rat := ((107468349729 : Rat) / 1099511627776)
def q11EdgeS004G024082P07AtanUp : Rat := ((53734174865 : Rat) / 549755813888)
def q11EdgeS004G024082P07AtanIndex : Nat := 3
theorem q11EdgeS004G024082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G024082P07AtanArgument = q11EdgeS004G024082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G024082P07AtanArgument = N3.frac (659331494023856750603) (603158306743750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (603158306743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603158306743749999999 rfl
  have hInt5 : (0 : Int) * 603158306743750000000 ≤ (659331494023856750603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659331494023856750603 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G024082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G024082P07AtanMagnitude = N3.frac (659331494023856750603) (603158306743750000000) := rfl
  have hInt8 : (603158306743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (603158306743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (659331494023856750603 : Int) * 603158306743750000000 = (659331494023856750603 : Int) * 603158306743750000000 := rfl
  have hBridge11 : q11EdgeS004G024082P07AtanArgument = q11EdgeS004G024082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G024082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G024082P07AtanMagnitude = q11EdgeS004G024082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G024082P07AtanMagnitude = N3.frac (659331494023856750603) (603158306743750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (603158306743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603158306743749999999 rfl
  have hInt5 : (1 : Int) * 603158306743750000000 < (659331494023856750603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56173187280106750602 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G024082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (603158306743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (659331494023856750603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (659331494023856750603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 603158306743750000000 * (659331494023856750603 : Int) = (603158306743750000000 : Int) * 1 * (659331494023856750603 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G024082P07AtanMagnitude) = N3.frac (603158306743750000000) (659331494023856750603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G024082P07AtanReduced = N3.frac (603158306743750000000) (659331494023856750603) := rfl
  have hInt14 : (659331494023856750603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (659331494023856750603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (603158306743750000000 : Int) * 659331494023856750603 = (603158306743750000000 : Int) * 659331494023856750603 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G024082P07AtanMagnitude) = q11EdgeS004G024082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G024082P07AtanIndex_exact : atIdx q11EdgeS004G024082P07AtanReduced = q11EdgeS004G024082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G024082P07AtanReduced = N3.frac (603158306743750000000) (659331494023856750603) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (659331494023856750603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 659331494023856750602 rfl
  have hInt12 : (1 : Int) * 659331494023856750603 ≤ (603158306743750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4165934959926143249397 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (659331494023856750603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 659331494023856750602 rfl
  have hInt24 : (3 : Int) * 659331494023856750603 ≤ (603158306743750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2847271971878429748191 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (659331494023856750603 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 659331494023856750602 rfl
  have hInt36 : (5 : Int) * 659331494023856750603 ≤ (603158306743750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1528608983830716246985 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G024082P07AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G024082P07AtanIndex]
theorem q11EdgeS004G024082P07AtanRatio_exact : (q11EdgeS004G024082P07AtanReduced - (q11EdgeS004G024082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G024082P07AtanReduced * ((q11EdgeS004G024082P07AtanIndex : Rat) / 4)) = q11EdgeS004G024082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G024082P07AtanReduced = N3.frac (603158306743750000000) (659331494023856750603) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G024082P07AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G024082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G024082P07AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G024082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (659331494023856750603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2637325976095427002412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((603158306743750000000 : Int) * 4 - (3 : Int) * 659331494023856750603) * (2637325976095427002412 : Int) = (434638744903429748191 : Int) * 659331494023856750603 * 4 := rfl
  have hBridge16 : (q11EdgeS004G024082P07AtanReduced - ((q11EdgeS004G024082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (434638744903429748191) (2637325976095427002412) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (659331494023856750603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (659331494023856750603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (603158306743750000000 : Int) * (3 : Int) * (659331494023856750603 : Int) = (452368730057812500000 : Int) * 659331494023856750603 * 4 := rfl
  have hBridge22 : (q11EdgeS004G024082P07AtanReduced * ((q11EdgeS004G024082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (452368730057812500000) (659331494023856750603) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (659331494023856750603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (659331494023856750603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 659331494023856750603 + (452368730057812500000 : Int) * 1) * (659331494023856750603 : Int) = (1111700224081669250603 : Int) * 1 * 659331494023856750603 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G024082P07AtanReduced * ((q11EdgeS004G024082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1111700224081669250603) (659331494023856750603) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2637325976095427002412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (659331494023856750603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4446800896326677002412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1111700224081669250603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (434638744903429748191 : Int) * 659331494023856750603 * (4446800896326677002412 : Int) = (434638744903429748191 : Int) * 2637325976095427002412 * (1111700224081669250603 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082P07AtanReduced - ((q11EdgeS004G024082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P07AtanReduced * ((q11EdgeS004G024082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (434638744903429748191) (4446800896326677002412) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G024082P07AtanRatio = N3.frac (434638744903429748191) (4446800896326677002412) := rfl
  have hInt35 : (4446800896326677002412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4446800896326677002412 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (434638744903429748191 : Int) * 4446800896326677002412 = (434638744903429748191 : Int) * 4446800896326677002412 := rfl
  have hBridge38 : ((q11EdgeS004G024082P07AtanReduced - ((q11EdgeS004G024082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G024082P07AtanReduced * ((q11EdgeS004G024082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G024082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G024082P07AtanDown_exact : rdn q11EdgeS004G024082P07AtanRatio = q11EdgeS004G024082P07AtanDown := by
  have hBridge1 : q11EdgeS004G024082P07AtanRatio = N3.frac (434638744903429748191) (4446800896326677002412) := rfl
  have hInt2 : 0 < (4446800896326677002412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (107468349729 : Int) * 4446800896326677002412 ≤ (434638744903429748191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1621670831114008806868 rfl
  have hInt4 : (434638744903429748191 : Int) * 1099511627776 < ((107468349729 : Int)+1) * 4446800896326677002412 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2825130065212668195543 rfl
  have hBridge5 : (rdn q11EdgeS004G024082P07AtanRatio) = N3.frac (107468349729) 1099511627776 := root129_rdn_cert (107468349729 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107468349729 : Int) * 1099511627776 = (107468349729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G024082P07AtanRatio) = q11EdgeS004G024082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G024082P07AtanUp_exact : rup q11EdgeS004G024082P07AtanRatio = q11EdgeS004G024082P07AtanUp := by
  have hBridge1 : q11EdgeS004G024082P07AtanRatio = N3.frac (434638744903429748191) (4446800896326677002412) := rfl
  have hInt2 : 0 < (4446800896326677002412 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((107468349730 : Int)-1) * 4446800896326677002412 < (434638744903429748191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1621670831114008806867 rfl
  have hInt4 : (434638744903429748191 : Int) * 1099511627776 ≤ (107468349730 : Int) * 4446800896326677002412 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2825130065212668195544 rfl
  have hBridge5 : (rup q11EdgeS004G024082P07AtanRatio) = N3.frac (107468349730) 1099511627776 := root129_rup_cert (107468349730 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G024082P07AtanUp = N3.frac (53734174865) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (107468349730 : Int) * 549755813888 = (53734174865 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G024082P07AtanRatio) = q11EdgeS004G024082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G024082P07AtanH0 : Rat := ((991018312464762894162144121052162612171265535258932403743523386999849860046603082348942701850370912547928577584016981416477 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G024082P07AtanH1 : Rat := ((817673128035034124504818913712132961589562359947605554204694823931215513385148669043624903879139689 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G024082P07AtanH2 : Rat := ((135125693939087826427786448834567304294712379209076100116916484661399576477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G024082P07AtanH3 : Rat := ((15957995446888598504705333450901230174795418290055 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G024082P07AtanH4 : Rat := ((13194239000019649032406967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G024082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G024082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G024082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G024082P07AtanP1 : Rat := ((11549446193474654373441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G024082P07AtanP2 : Rat := ((133389707375966183541883212294452668286180481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G024082P07AtanP3 : Rat := ((1540577248102050666182559887355853747069338810061766440488099005121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G024082P07AtanP4 : Rat := ((17792814033845887270470618999400693506009112325413847613822448372821380401845883705391361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G024082P07AtanP5 : Rat := ((205497148314403792881631403310901758256896731500655972252199710877584883714525854021999862606566160889149243201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G024082P07AtanP6 : Rat := ((2373378257369687372938603892184046596913567918614526862138366254860685959651679728765271165379136378299117968085972517280109984224641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G024082P07AtanH6_exact : hsum (-q11EdgeS004G024082P07AtanDown ^ 2) 6 0 = q11EdgeS004G024082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107468349729 : Int) * (107468349729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07AtanDown ^ 2) = (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) := pow_two q11EdgeS004G024082P07AtanDown
  have hBridge8 : (q11EdgeS004G024082P07AtanDown ^ 2) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P07AtanDown ^ 2)) = N3.frac (-11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G024082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G024082P07AtanH5_exact : hsum (-q11EdgeS004G024082P07AtanDown ^ 2) 5 1 = q11EdgeS004G024082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107468349729 : Int) * (107468349729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07AtanDown ^ 2) = (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) := pow_two q11EdgeS004G024082P07AtanDown
  have hBridge8 : (q11EdgeS004G024082P07AtanDown ^ 2) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P07AtanDown ^ 2)) = N3.frac (-11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11549446193474654373441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH6)) = q11EdgeS004G024082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P07AtanDown ^ 2) 5 0 q11EdgeS004G024082P07AtanH6 q11EdgeS004G024082P07AtanH5 q11EdgeS004G024082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eeeaa056a240d4f2 : q11EdgeS004G024082P07AtanH4 = N3.frac (13194239000019649032406967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanH4_exact : hsum (-q11EdgeS004G024082P07AtanDown ^ 2) 4 2 = q11EdgeS004G024082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107468349729 : Int) * (107468349729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07AtanDown ^ 2) = (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) := pow_two q11EdgeS004G024082P07AtanDown
  have hBridge8 : (q11EdgeS004G024082P07AtanDown ^ 2) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P07AtanDown ^ 2)) = N3.frac (-11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P07AtanH4 = N3.frac (13194239000019649032406967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eeeaa056a240d4f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11549446193474654373441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11549446193474654373441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH5) = N3.frac (-11549446193474654373441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11549446193474654373441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13194239000019649032406967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH5)) = N3.frac (13194239000019649032406967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13194239000019649032406967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13194239000019649032406967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH5)) = q11EdgeS004G024082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P07AtanDown ^ 2) 4 1 q11EdgeS004G024082P07AtanH5 q11EdgeS004G024082P07AtanH4 q11EdgeS004G024082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_205f331619fec048 : q11EdgeS004G024082P07AtanH3 = N3.frac (15957995446888598504705333450901230174795418290055) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanH3_exact : hsum (-q11EdgeS004G024082P07AtanDown ^ 2) 3 3 = q11EdgeS004G024082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107468349729 : Int) * (107468349729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07AtanDown ^ 2) = (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) := pow_two q11EdgeS004G024082P07AtanDown
  have hBridge8 : (q11EdgeS004G024082P07AtanDown ^ 2) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P07AtanDown ^ 2)) = N3.frac (-11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P07AtanH3 = N3.frac (15957995446888598504705333450901230174795418290055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_205f331619fec048
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P07AtanH4 = N3.frac (13194239000019649032406967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eeeaa056a240d4f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11549446193474654373441 : Int) * (13194239000019649032406967 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-16931794821619085076457101282554720202834240383 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH4) = N3.frac (-16931794821619085076457101282554720202834240383) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-16931794821619085076457101282554720202834240383 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15957995446888598504705333450901230174795418290055 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH4)) = N3.frac (15957995446888598504705333450901230174795418290055) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15957995446888598504705333450901230174795418290055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15957995446888598504705333450901230174795418290055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH4)) = q11EdgeS004G024082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P07AtanDown ^ 2) 3 2 q11EdgeS004G024082P07AtanH4 q11EdgeS004G024082P07AtanH3 q11EdgeS004G024082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec35cab20f83663d : q11EdgeS004G024082P07AtanH2 = N3.frac (135125693939087826427786448834567304294712379209076100116916484661399576477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanH2_exact : hsum (-q11EdgeS004G024082P07AtanDown ^ 2) 2 4 = q11EdgeS004G024082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107468349729 : Int) * (107468349729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07AtanDown ^ 2) = (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) := pow_two q11EdgeS004G024082P07AtanDown
  have hBridge8 : (q11EdgeS004G024082P07AtanDown ^ 2) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P07AtanDown ^ 2)) = N3.frac (-11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P07AtanH2 = N3.frac (135125693939087826427786448834567304294712379209076100116916484661399576477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec35cab20f83663d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P07AtanH3 = N3.frac (15957995446888598504705333450901230174795418290055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_205f331619fec048
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-11549446193474654373441 : Int) * (15957995446888598504705333450901230174795418290055 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-184306009769553390025491744527484284800776170069311931689438567626429255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH3) = N3.frac (-184306009769553390025491744527484284800776170069311931689438567626429255) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-184306009769553390025491744527484284800776170069311931689438567626429255 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135125693939087826427786448834567304294712379209076100116916484661399576477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH3)) = N3.frac (135125693939087826427786448834567304294712379209076100116916484661399576477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135125693939087826427786448834567304294712379209076100116916484661399576477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135125693939087826427786448834567304294712379209076100116916484661399576477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH3)) = q11EdgeS004G024082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P07AtanDown ^ 2) 2 3 q11EdgeS004G024082P07AtanH3 q11EdgeS004G024082P07AtanH2 q11EdgeS004G024082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_81431315dea42a19 : q11EdgeS004G024082P07AtanH1 = N3.frac (817673128035034124504818913712132961589562359947605554204694823931215513385148669043624903879139689) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanH1_exact : hsum (-q11EdgeS004G024082P07AtanDown ^ 2) 1 5 = q11EdgeS004G024082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107468349729 : Int) * (107468349729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07AtanDown ^ 2) = (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) := pow_two q11EdgeS004G024082P07AtanDown
  have hBridge8 : (q11EdgeS004G024082P07AtanDown ^ 2) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P07AtanDown ^ 2)) = N3.frac (-11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P07AtanH1 = N3.frac (817673128035034124504818913712132961589562359947605554204694823931215513385148669043624903879139689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81431315dea42a19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P07AtanH2 = N3.frac (135125693939087826427786448834567304294712379209076100116916484661399576477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ec35cab20f83663d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11549446193474654373441 : Int) * (135125693939087826427786448834567304294712379209076100116916484661399576477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1560626931505419072421481054381534177492960386568587408305398360113027013465980905071833197147357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH2) = N3.frac (-1560626931505419072421481054381534177492960386568587408305398360113027013465980905071833197147357) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1560626931505419072421481054381534177492960386568587408305398360113027013465980905071833197147357 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817673128035034124504818913712132961589562359947605554204694823931215513385148669043624903879139689 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH2)) = N3.frac (817673128035034124504818913712132961589562359947605554204694823931215513385148669043624903879139689) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817673128035034124504818913712132961589562359947605554204694823931215513385148669043624903879139689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817673128035034124504818913712132961589562359947605554204694823931215513385148669043624903879139689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH2)) = q11EdgeS004G024082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P07AtanDown ^ 2) 1 4 q11EdgeS004G024082P07AtanH2 q11EdgeS004G024082P07AtanH1 q11EdgeS004G024082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9496655767fb7fad : q11EdgeS004G024082P07AtanH0 = N3.frac (991018312464762894162144121052162612171265535258932403743523386999849860046603082348942701850370912547928577584016981416477) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanH0_exact : hsum (-q11EdgeS004G024082P07AtanDown ^ 2) 0 6 = q11EdgeS004G024082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (107468349729 : Int) * (107468349729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G024082P07AtanDown ^ 2) = (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) := pow_two q11EdgeS004G024082P07AtanDown
  have hBridge8 : (q11EdgeS004G024082P07AtanDown ^ 2) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G024082P07AtanDown ^ 2)) = N3.frac (-11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G024082P07AtanH0 = N3.frac (991018312464762894162144121052162612171265535258932403743523386999849860046603082348942701850370912547928577584016981416477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9496655767fb7fad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G024082P07AtanH1 = N3.frac (817673128035034124504818913712132961589562359947605554204694823931215513385148669043624903879139689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_81431315dea42a19
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-11549446193474654373441 : Int) * (817673128035034124504818913712132961589562359947605554204694823931215513385148669043624903879139689 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3147890598696912855384760168996959445671194980318648696280465268299474429880777583470759162482152554894143625490803533283 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH1) = N3.frac (-3147890598696912855384760168996959445671194980318648696280465268299474429880777583470759162482152554894143625490803533283) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3147890598696912855384760168996959445671194980318648696280465268299474429880777583470759162482152554894143625490803533283 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991018312464762894162144121052162612171265535258932403743523386999849860046603082348942701850370912547928577584016981416477 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH1)) = N3.frac (991018312464762894162144121052162612171265535258932403743523386999849860046603082348942701850370912547928577584016981416477) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991018312464762894162144121052162612171265535258932403743523386999849860046603082348942701850370912547928577584016981416477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991018312464762894162144121052162612171265535258932403743523386999849860046603082348942701850370912547928577584016981416477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G024082P07AtanDown ^ 2)) * q11EdgeS004G024082P07AtanH1)) = q11EdgeS004G024082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G024082P07AtanDown ^ 2) 0 5 q11EdgeS004G024082P07AtanH1 q11EdgeS004G024082P07AtanH0 q11EdgeS004G024082P07AtanH1_exact hBridge33
theorem q11EdgeS004G024082P07AtanP0_exact : (q11EdgeS004G024082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G024082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G024082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G024082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4494d9f640cbd84a : q11EdgeS004G024082P07AtanP1 = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanP1_exact : (q11EdgeS004G024082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G024082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G024082P07AtanP1 = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4494d9f640cbd84a
  have hBridge2 : q11EdgeS004G024082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107468349729 : Int) * (107468349729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P07AtanDown ^ 2) = (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) := pow_two q11EdgeS004G024082P07AtanDown
  have hBridge10 : (q11EdgeS004G024082P07AtanDown ^ 2) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11549446193474654373441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P07AtanP0 * (q11EdgeS004G024082P07AtanDown ^ 2)) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11549446193474654373441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11549446193474654373441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P07AtanP0 * (q11EdgeS004G024082P07AtanDown ^ 2)) = q11EdgeS004G024082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P07AtanDown ^ 2) 0 q11EdgeS004G024082P07AtanP0 q11EdgeS004G024082P07AtanP1 q11EdgeS004G024082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_162cdc9690a19181 : q11EdgeS004G024082P07AtanP2 = N3.frac (133389707375966183541883212294452668286180481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanP2_exact : (q11EdgeS004G024082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G024082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G024082P07AtanP2 = N3.frac (133389707375966183541883212294452668286180481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_162cdc9690a19181
  have hBridge2 : q11EdgeS004G024082P07AtanP1 = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4494d9f640cbd84a
  have hBridge3 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107468349729 : Int) * (107468349729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P07AtanDown ^ 2) = (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) := pow_two q11EdgeS004G024082P07AtanDown
  have hBridge10 : (q11EdgeS004G024082P07AtanDown ^ 2) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11549446193474654373441 : Int) * (11549446193474654373441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (133389707375966183541883212294452668286180481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P07AtanP1 * (q11EdgeS004G024082P07AtanDown ^ 2)) = N3.frac (133389707375966183541883212294452668286180481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133389707375966183541883212294452668286180481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (133389707375966183541883212294452668286180481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P07AtanP1 * (q11EdgeS004G024082P07AtanDown ^ 2)) = q11EdgeS004G024082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P07AtanDown ^ 2) 1 q11EdgeS004G024082P07AtanP1 q11EdgeS004G024082P07AtanP2 q11EdgeS004G024082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_39d8e98d266ad64d : q11EdgeS004G024082P07AtanP3 = N3.frac (1540577248102050666182559887355853747069338810061766440488099005121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanP3_exact : (q11EdgeS004G024082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G024082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G024082P07AtanP3 = N3.frac (1540577248102050666182559887355853747069338810061766440488099005121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_39d8e98d266ad64d
  have hBridge2 : q11EdgeS004G024082P07AtanP2 = N3.frac (133389707375966183541883212294452668286180481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_162cdc9690a19181
  have hBridge3 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107468349729 : Int) * (107468349729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P07AtanDown ^ 2) = (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) := pow_two q11EdgeS004G024082P07AtanDown
  have hBridge10 : (q11EdgeS004G024082P07AtanDown ^ 2) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133389707375966183541883212294452668286180481 : Int) * (11549446193474654373441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1540577248102050666182559887355853747069338810061766440488099005121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P07AtanP2 * (q11EdgeS004G024082P07AtanDown ^ 2)) = N3.frac (1540577248102050666182559887355853747069338810061766440488099005121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1540577248102050666182559887355853747069338810061766440488099005121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1540577248102050666182559887355853747069338810061766440488099005121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P07AtanP2 * (q11EdgeS004G024082P07AtanDown ^ 2)) = q11EdgeS004G024082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P07AtanDown ^ 2) 2 q11EdgeS004G024082P07AtanP2 q11EdgeS004G024082P07AtanP3 q11EdgeS004G024082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c5cb3af0bcc76b14 : q11EdgeS004G024082P07AtanP4 = N3.frac (17792814033845887270470618999400693506009112325413847613822448372821380401845883705391361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanP4_exact : (q11EdgeS004G024082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G024082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G024082P07AtanP4 = N3.frac (17792814033845887270470618999400693506009112325413847613822448372821380401845883705391361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5cb3af0bcc76b14
  have hBridge2 : q11EdgeS004G024082P07AtanP3 = N3.frac (1540577248102050666182559887355853747069338810061766440488099005121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_39d8e98d266ad64d
  have hBridge3 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107468349729 : Int) * (107468349729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P07AtanDown ^ 2) = (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) := pow_two q11EdgeS004G024082P07AtanDown
  have hBridge10 : (q11EdgeS004G024082P07AtanDown ^ 2) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1540577248102050666182559887355853747069338810061766440488099005121 : Int) * (11549446193474654373441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17792814033845887270470618999400693506009112325413847613822448372821380401845883705391361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P07AtanP3 * (q11EdgeS004G024082P07AtanDown ^ 2)) = N3.frac (17792814033845887270470618999400693506009112325413847613822448372821380401845883705391361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17792814033845887270470618999400693506009112325413847613822448372821380401845883705391361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17792814033845887270470618999400693506009112325413847613822448372821380401845883705391361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P07AtanP3 * (q11EdgeS004G024082P07AtanDown ^ 2)) = q11EdgeS004G024082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P07AtanDown ^ 2) 3 q11EdgeS004G024082P07AtanP3 q11EdgeS004G024082P07AtanP4 q11EdgeS004G024082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_243f9bf4153e6767 : q11EdgeS004G024082P07AtanP5 = N3.frac (205497148314403792881631403310901758256896731500655972252199710877584883714525854021999862606566160889149243201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanP5_exact : (q11EdgeS004G024082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G024082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G024082P07AtanP5 = N3.frac (205497148314403792881631403310901758256896731500655972252199710877584883714525854021999862606566160889149243201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_243f9bf4153e6767
  have hBridge2 : q11EdgeS004G024082P07AtanP4 = N3.frac (17792814033845887270470618999400693506009112325413847613822448372821380401845883705391361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5cb3af0bcc76b14
  have hBridge3 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107468349729 : Int) * (107468349729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P07AtanDown ^ 2) = (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) := pow_two q11EdgeS004G024082P07AtanDown
  have hBridge10 : (q11EdgeS004G024082P07AtanDown ^ 2) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17792814033845887270470618999400693506009112325413847613822448372821380401845883705391361 : Int) * (11549446193474654373441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (205497148314403792881631403310901758256896731500655972252199710877584883714525854021999862606566160889149243201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P07AtanP4 * (q11EdgeS004G024082P07AtanDown ^ 2)) = N3.frac (205497148314403792881631403310901758256896731500655972252199710877584883714525854021999862606566160889149243201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205497148314403792881631403310901758256896731500655972252199710877584883714525854021999862606566160889149243201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (205497148314403792881631403310901758256896731500655972252199710877584883714525854021999862606566160889149243201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P07AtanP4 * (q11EdgeS004G024082P07AtanDown ^ 2)) = q11EdgeS004G024082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P07AtanDown ^ 2) 4 q11EdgeS004G024082P07AtanP4 q11EdgeS004G024082P07AtanP5 q11EdgeS004G024082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e3fb3fb7341fc518 : q11EdgeS004G024082P07AtanP6 = N3.frac (2373378257369687372938603892184046596913567918614526862138366254860685959651679728765271165379136378299117968085972517280109984224641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanP6_exact : (q11EdgeS004G024082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G024082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G024082P07AtanP6 = N3.frac (2373378257369687372938603892184046596913567918614526862138366254860685959651679728765271165379136378299117968085972517280109984224641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e3fb3fb7341fc518
  have hBridge2 : q11EdgeS004G024082P07AtanP5 = N3.frac (205497148314403792881631403310901758256896731500655972252199710877584883714525854021999862606566160889149243201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_243f9bf4153e6767
  have hBridge3 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (107468349729 : Int) * (107468349729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11549446193474654373441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G024082P07AtanDown ^ 2) = (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanDown) := pow_two q11EdgeS004G024082P07AtanDown
  have hBridge10 : (q11EdgeS004G024082P07AtanDown ^ 2) = N3.frac (11549446193474654373441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205497148314403792881631403310901758256896731500655972252199710877584883714525854021999862606566160889149243201 : Int) * (11549446193474654373441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2373378257369687372938603892184046596913567918614526862138366254860685959651679728765271165379136378299117968085972517280109984224641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G024082P07AtanP5 * (q11EdgeS004G024082P07AtanDown ^ 2)) = N3.frac (2373378257369687372938603892184046596913567918614526862138366254860685959651679728765271165379136378299117968085972517280109984224641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2373378257369687372938603892184046596913567918614526862138366254860685959651679728765271165379136378299117968085972517280109984224641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2373378257369687372938603892184046596913567918614526862138366254860685959651679728765271165379136378299117968085972517280109984224641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G024082P07AtanP5 * (q11EdgeS004G024082P07AtanDown ^ 2)) = q11EdgeS004G024082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G024082P07AtanDown ^ 2) 5 q11EdgeS004G024082P07AtanP5 q11EdgeS004G024082P07AtanP6 q11EdgeS004G024082P07AtanP5_exact hBridge19
def q11EdgeS004G024082P07AtanSeries : QI := ⟨((128754350592293102745580295840734926204414904343917051215522022393839472075131821476162399466680402262117888666363712370733511150643164794761665102954728808603 : Rat) / (385 * 2 ^ 520)), ((128754350593510083517786083757767882528102064257135637308061759567544041058692887004189640673433427760849015614290317874837883330421306791847651366778677731173 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS004G024082P07AtanShifted : QI := ⟨((93376545427789161837992172351281816496713801882592534110510513261936992729153555405276493650388877256273450982495891954437806574587961893980364974850978818470919609182195627 : Rat) / (36716461181640625 * 2 ^ 520)), ((93376545427905222168719488393858425029983796219392322994374353695914325347377651679072618897348284518004095177933698608980491293647047936599892052193383601386408853685792853 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS004G024082P07AtanPositive : QI := ⟨((104583907379449452446434089622085151524968620993701066389281905506415735799500140223565038775300325323762373420338550061192407983786559716452276939076829596421154562828275627 : Rat) / (36716461181640625 * 2 ^ 520)), ((104583907379565512777791533356681767368216154347140168109947449534256358389699770085719669778067632437308047108549093265986638389540201072741078338304317317499409548892827733 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS004G024082P07AtanValue : QI := ⟨((912443808597 : Rat) / 1099511627776), ((912443808599 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0da5669def048d0a : q11EdgeS004G024082P07AtanSeries.lo = N3.frac (128754350592293102745580295840734926204414904343917051215522022393839472075131821476162399466680402262117888666363712370733511150643164794761665102954728808603) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c4b0ed0f582c0d0d : q11EdgeS004G024082P07AtanSeries.hi = N3.frac (128754350593510083517786083757767882528102064257135637308061759567544041058692887004189640673433427760849015614290317874837883330421306791847651366778677731173) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanSeries_exact : atser q11EdgeS004G024082P07AtanRatio = q11EdgeS004G024082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G024082P07AtanRatio q11EdgeS004G024082P07AtanDown q11EdgeS004G024082P07AtanUp q11EdgeS004G024082P07AtanH0 q11EdgeS004G024082P07AtanP6 q11EdgeS004G024082P07AtanSeries
    q11EdgeS004G024082P07AtanDown_exact q11EdgeS004G024082P07AtanUp_exact q11EdgeS004G024082P07AtanH0_exact q11EdgeS004G024082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P07AtanDown = N3.frac (107468349729) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G024082P07AtanUp = N3.frac (53734174865) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G024082P07AtanH0 = N3.frac (991018312464762894162144121052162612171265535258932403743523386999849860046603082348942701850370912547928577584016981416477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9496655767fb7fad
  have hBridge7 : q11EdgeS004G024082P07AtanP6 = N3.frac (2373378257369687372938603892184046596913567918614526862138366254860685959651679728765271165379136378299117968085972517280109984224641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e3fb3fb7341fc518
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (107468349729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107468349729 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G024082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (107468349729 : Int) * (991018312464762894162144121052162612171265535258932403743523386999849860046603082348942701850370912547928577584016981416477 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (106503102591806538698879516833735123056599756587731328136679600172790476829980044292325561095837836658069662850312646839540844039084733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanH0) = N3.frac (106503102591806538698879516833735123056599756587731328136679600172790476829980044292325561095837836658069662850312646839540844039084733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (107468349729 : Int) * (2373378257369687372938603892184046596913567918614526862138366254860685959651679728765271165379136378299117968085972517280109984224641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (255063044602210134238361133530235729311539609062860581960150913466060144884686700113246022950484425183036055966491155226141355640238391887472289 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanP6) = N3.frac (255063044602210134238361133530235729311539609062860581960150913466060144884686700113246022950484425183036055966491155226141355640238391887472289) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (255063044602210134238361133530235729311539609062860581960150913466060144884686700113246022950484425183036055966491155226141355640238391887472289 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (19620234200170010326027779502325825331656893004835429381550070266620011144975900008711232534652648091002773535883935017395488895402953222113253 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanP6) / (13 : Rat)) = N3.frac (19620234200170010326027779502325825331656893004835429381550070266620011144975900008711232534652648091002773535883935017395488895402953222113253) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((106503102591806538698879516833735123056599756587731328136679600172790476829980044292325561095837836658069662850312646839540844039084733 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (19620234200170010326027779502325825331656893004835429381550070266620011144975900008711232534652648091002773535883935017395488895402953222113253 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (128754350592293102745580295840734926204414904343917051215522022393839472075131821476162399466680402262117888666363712370733511150643164794761665102954728808603 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanH0) - ((q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanP6) / (13 : Rat))) = N3.frac (128754350592293102745580295840734926204414904343917051215522022393839472075131821476162399466680402262117888666363712370733511150643164794761665102954728808603) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((106503102591806538698879516833735123056599756587731328136679600172790476829980044292325561095837836658069662850312646839540844039084733 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (19620234200170010326027779502325825331656893004835429381550070266620011144975900008711232534652648091002773535883935017395488895402953222113253 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (128754350592308210325914426748685967594631695229422427023135745674463265629237118884744030909687109911169571205393784506356141780606559321211125376935756013413 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanH0) + ((q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanP6) / (13 : Rat))) = N3.frac (128754350592308210325914426748685967594631695229422427023135745674463265629237118884744030909687109911169571205393784506356141780606559321211125376935756013413) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((53734174865 : Int) * 1099511627776 - (107468349729 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G024082P07AtanUp - q11EdgeS004G024082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((128754350592308210325914426748685967594631695229422427023135745674463265629237118884744030909687109911169571205393784506356141780606559321211125376935756013413 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (128754350593510083517786083757767882528102064257135637308061759567544041058692887004189640673433427760849015614290317874837883330421306791847651366778677731173 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanH0) + ((q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P07AtanUp - q11EdgeS004G024082P07AtanDown)) = N3.frac (128754350593510083517786083757767882528102064257135637308061759567544041058692887004189640673433427760849015614290317874837883330421306791847651366778677731173) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G024082P07AtanSeries.lo = N3.frac (128754350592293102745580295840734926204414904343917051215522022393839472075131821476162399466680402262117888666363712370733511150643164794761665102954728808603) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0da5669def048d0a
  have hBridge52 : q11EdgeS004G024082P07AtanSeries.hi = N3.frac (128754350593510083517786083757767882528102064257135637308061759567544041058692887004189640673433427760849015614290317874837883330421306791847651366778677731173) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4b0ed0f582c0d0d
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (128754350592293102745580295840734926204414904343917051215522022393839472075131821476162399466680402262117888666363712370733511150643164794761665102954728808603 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (128754350592293102745580295840734926204414904343917051215522022393839472075131821476162399466680402262117888666363712370733511150643164794761665102954728808603 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanH0) - ((q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanP6) / (13 : Rat))) = q11EdgeS004G024082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (128754350593510083517786083757767882528102064257135637308061759567544041058692887004189640673433427760849015614290317874837883330421306791847651366778677731173 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (128754350593510083517786083757767882528102064257135637308061759567544041058692887004189640673433427760849015614290317874837883330421306791847651366778677731173 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanH0) + ((q11EdgeS004G024082P07AtanDown * q11EdgeS004G024082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G024082P07AtanUp - q11EdgeS004G024082P07AtanDown)) = q11EdgeS004G024082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a52ef7b716f44c23 : q11EdgeS004G024082P07AtanShifted.lo = N3.frac (93376545427789161837992172351281816496713801882592534110510513261936992729153555405276493650388877256273450982495891954437806574587961893980364974850978818470919609182195627) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e66c1f9cb3a40aa0 : q11EdgeS004G024082P07AtanShifted.hi = N3.frac (93376545427905222168719488393858425029983796219392322994374353695914325347377651679072618897348284518004095177933698608980491293647047936599892052193383601386408853685792853) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanShifted_exact : atanS q11EdgeS004G024082P07AtanReduced = q11EdgeS004G024082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G024082P07AtanReduced q11EdgeS004G024082P07AtanRatio q11EdgeS004G024082P07AtanIndex q11EdgeS004G024082P07AtanSeries q11EdgeS004G024082P07AtanShifted
    q11EdgeS004G024082P07AtanIndex_exact q11EdgeS004G024082P07AtanRatio_exact q11EdgeS004G024082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G024082P07AtanSeries.lo = N3.frac (128754350592293102745580295840734926204414904343917051215522022393839472075131821476162399466680402262117888666363712370733511150643164794761665102954728808603) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0da5669def048d0a
  have hBridge9 : q11EdgeS004G024082P07AtanSeries.hi = N3.frac (128754350593510083517786083757767882528102064257135637308061759567544041058692887004189640673433427760849015614290317874837883330421306791847651366778677731173) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c4b0ed0f582c0d0d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((643501108793284386802 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (128754350592293102745580295840734926204414904343917051215522022393839472075131821476162399466680402262117888666363712370733511150643164794761665102954728808603 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (93376545427789161837992172351281816496713801882592534110510513261936992729153555405276493650388877256273450982495891954437806574587961893980364974850978818470919609182195627 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G024082P07AtanSeries.lo) = N3.frac (93376545427789161837992172351281816496713801882592534110510513261936992729153555405276493650388877256273450982495891954437806574587961893980364974850978818470919609182195627) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((643501108793284386803 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (128754350593510083517786083757767882528102064257135637308061759567544041058692887004189640673433427760849015614290317874837883330421306791847651366778677731173 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (93376545427905222168719488393858425029983796219392322994374353695914325347377651679072618897348284518004095177933698608980491293647047936599892052193383601386408853685792853 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G024082P07AtanSeries.hi) = N3.frac (93376545427905222168719488393858425029983796219392322994374353695914325347377651679072618897348284518004095177933698608980491293647047936599892052193383601386408853685792853) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G024082P07AtanShifted.lo = N3.frac (93376545427789161837992172351281816496713801882592534110510513261936992729153555405276493650388877256273450982495891954437806574587961893980364974850978818470919609182195627) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a52ef7b716f44c23
  have hBridge21 : q11EdgeS004G024082P07AtanShifted.hi = N3.frac (93376545427905222168719488393858425029983796219392322994374353695914325347377651679072618897348284518004095177933698608980491293647047936599892052193383601386408853685792853) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e66c1f9cb3a40aa0
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (93376545427789161837992172351281816496713801882592534110510513261936992729153555405276493650388877256273450982495891954437806574587961893980364974850978818470919609182195627 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (93376545427789161837992172351281816496713801882592534110510513261936992729153555405276493650388877256273450982495891954437806574587961893980364974850978818470919609182195627 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G024082P07AtanSeries.lo) = q11EdgeS004G024082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (93376545427905222168719488393858425029983796219392322994374353695914325347377651679072618897348284518004095177933698608980491293647047936599892052193383601386408853685792853 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (93376545427905222168719488393858425029983796219392322994374353695914325347377651679072618897348284518004095177933698608980491293647047936599892052193383601386408853685792853 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G024082P07AtanSeries.hi) = q11EdgeS004G024082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G024082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_65ed656fd7140d6a : q11EdgeS004G024082P07AtanPositive.lo = N3.frac (104583907379449452446434089622085151524968620993701066389281905506415735799500140223565038775300325323762373420338550061192407983786559716452276939076829596421154562828275627) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e6a8c58f6fcf81a : q11EdgeS004G024082P07AtanPositive.hi = N3.frac (104583907379565512777791533356681767368216154347140168109947449534256358389699770085719669778067632437308047108549093265986638389540201072741078338304317317499409548892827733) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G024082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G024082P07AtanPositive_exact : atanP q11EdgeS004G024082P07AtanMagnitude = q11EdgeS004G024082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G024082P07AtanMagnitude q11EdgeS004G024082P07AtanReduced q11EdgeS004G024082P07AtanShifted q11EdgeS004G024082P07AtanPositive
    q11EdgeS004G024082P07AtanReduced_exact q11EdgeS004G024082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P07AtanMagnitude = N3.frac (659331494023856750603) (603158306743750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (603158306743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603158306743749999999 rfl
  have hInt7 : (1 : Int) * 603158306743750000000 < (659331494023856750603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56173187280106750602 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G024082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G024082P07AtanShifted.lo = N3.frac (93376545427789161837992172351281816496713801882592534110510513261936992729153555405276493650388877256273450982495891954437806574587961893980364974850978818470919609182195627) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a52ef7b716f44c23
  have hBridge24 : q11EdgeS004G024082P07AtanShifted.hi = N3.frac (93376545427905222168719488393858425029983796219392322994374353695914325347377651679072618897348284518004095177933698608980491293647047936599892052193383601386408853685792853) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e66c1f9cb3a40aa0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (93376545427905222168719488393858425029983796219392322994374353695914325347377651679072618897348284518004095177933698608980491293647047936599892052193383601386408853685792853 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (104583907379449452446434089622085151524968620993701066389281905506415735799500140223565038775300325323762373420338550061192407983786559716452276939076829596421154562828275627 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P07AtanShifted.hi) = N3.frac (104583907379449452446434089622085151524968620993701066389281905506415735799500140223565038775300325323762373420338550061192407983786559716452276939076829596421154562828275627) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (93376545427789161837992172351281816496713801882592534110510513261936992729153555405276493650388877256273450982495891954437806574587961893980364974850978818470919609182195627 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (104583907379565512777791533356681767368216154347140168109947449534256358389699770085719669778067632437308047108549093265986638389540201072741078338304317317499409548892827733 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P07AtanShifted.lo) = N3.frac (104583907379565512777791533356681767368216154347140168109947449534256358389699770085719669778067632437308047108549093265986638389540201072741078338304317317499409548892827733) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G024082P07AtanPositive.lo = N3.frac (104583907379449452446434089622085151524968620993701066389281905506415735799500140223565038775300325323762373420338550061192407983786559716452276939076829596421154562828275627) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65ed656fd7140d6a
  have hBridge46 : q11EdgeS004G024082P07AtanPositive.hi = N3.frac (104583907379565512777791533356681767368216154347140168109947449534256358389699770085719669778067632437308047108549093265986638389540201072741078338304317317499409548892827733) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e6a8c58f6fcf81a
  have hInt47 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (104583907379449452446434089622085151524968620993701066389281905506415735799500140223565038775300325323762373420338550061192407983786559716452276939076829596421154562828275627 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (104583907379449452446434089622085151524968620993701066389281905506415735799500140223565038775300325323762373420338550061192407983786559716452276939076829596421154562828275627 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G024082P07AtanShifted.hi) = q11EdgeS004G024082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (104583907379565512777791533356681767368216154347140168109947449534256358389699770085719669778067632437308047108549093265986638389540201072741078338304317317499409548892827733 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (104583907379565512777791533356681767368216154347140168109947449534256358389699770085719669778067632437308047108549093265986638389540201072741078338304317317499409548892827733 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G024082P07AtanShifted.lo) = q11EdgeS004G024082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G024082P07AtanValue_exact : atanI q11EdgeS004G024082P07AtanArgument = q11EdgeS004G024082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G024082P07AtanArgument q11EdgeS004G024082P07AtanMagnitude q11EdgeS004G024082P07AtanPositive q11EdgeS004G024082P07AtanValue
    q11EdgeS004G024082P07AtanMagnitude_exact q11EdgeS004G024082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P07AtanArgument = N3.frac (659331494023856750603) (603158306743750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (603158306743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 603158306743749999999 rfl
  have hInt7 : (0 : Int) * 603158306743750000000 ≤ (659331494023856750603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659331494023856750603 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G024082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G024082P07AtanPositive.lo = N3.frac (104583907379449452446434089622085151524968620993701066389281905506415735799500140223565038775300325323762373420338550061192407983786559716452276939076829596421154562828275627) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65ed656fd7140d6a
  have hBridge10 : q11EdgeS004G024082P07AtanPositive.hi = N3.frac (104583907379565512777791533356681767368216154347140168109947449534256358389699770085719669778067632437308047108549093265986638389540201072741078338304317317499409548892827733) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e6a8c58f6fcf81a
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (912443808597 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (104583907379449452446434089622085151524968620993701066389281905506415735799500140223565038775300325323762373420338550061192407983786559716452276939076829596421154562828275627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 118303102153359553567361582838110847601710353635738110475580626427917246340761627347653464466836461272044197250001486186341558296069800107375185231776125416606997001957015552 rfl
  have hInt13 : (104583907379449452446434089622085151524968620993701066389281905506415735799500140223565038775300325323762373420338550061192407983786559716452276939076829596421154562828275627 : Int) * 1099511627776 < ((912443808597 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7722436250641908428146220489751719758630365136919883919526091243783904820818343015352434087710848778264940088909576547513306080946787525177963080414850583393002998042984447 rfl
  have hBridge14 : (rdn q11EdgeS004G024082P07AtanPositive.lo) = N3.frac (912443808597) 1099511627776 := root129_rdn_cert (912443808597 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((912443808599 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (104583907379565512777791533356681767368216154347140168109947449534256358389699770085719669778067632437308047108549093265986638389540201072741078338304317317499409548892827733 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 119887247600402987892511392060294535778048295439294888208112315203888509709518489453964570882996887068642919619570424015865857611465613299423490045389955022030879282385911807 rfl
  have hInt17 : (104583907379565512777791533356681767368216154347140168109947449534256358389699770085719669778067632437308047108549093265986638389540201072741078338304317317499409548892827733 : Int) * 1099511627776 ≤ (912443808599 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6138290803598474102996411267568031582292423333363106186994402467812641452061480909041327671550422981666217719340638717989006765550974333129658266801020977969120717614088192 rfl
  have hBridge18 : (rup q11EdgeS004G024082P07AtanPositive.hi) = N3.frac (912443808599) 1099511627776 := root129_rup_cert (912443808599 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G024082P07AtanValue.lo = N3.frac (912443808597) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G024082P07AtanValue.hi = N3.frac (912443808599) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (912443808597 : Int) * 1099511627776 = (912443808597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G024082P07AtanPositive.lo) = q11EdgeS004G024082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (912443808599 : Int) * 1099511627776 = (912443808599 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G024082P07AtanPositive.hi) = q11EdgeS004G024082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G024082P07 : EV := ⟨⟨((-11526480259 : Rat) / 274877906944), ((-11526480247 : Rat) / 274877906944)⟩, ⟨((426676895005 : Rat) / 2199023255552), ((426676895105 : Rat) / 2199023255552)⟩, ⟨((912443808597 : Rat) / 1099511627776), ((912443808599 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G024082P07AtU_exact : edge q11EdgeS004G024082P07U q11EdgeS004G024082Y = q11EdgeS004G024082P07 := by
  refine q11Edge082_exact q11EdgeS004G024082P07U q11EdgeS004G024082Y q11EdgeS004G024082P07LogArgument q11EdgeS004G024082P07AtanArgument q11EdgeS004G024082P07LogValue q11EdgeS004G024082P07AtanValue q11EdgeS004G024082P07
    q11EdgeS004G024082P07LogArgument_exact q11EdgeS004G024082P07AtanArgument_exact q11EdgeS004G024082P07LogValue_exact q11EdgeS004G024082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G024082P07U = N3.frac (659331494023856750603) (735997103180789875625) := rfl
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
  have hInt17 : 0 < (735997103180789875625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735997103180789875624 rfl
  have hInt18 : (0 : Int) * 735997103180789875625 ≤ (659331494023856750603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659331494023856750603 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G024082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1177595365089263801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177595365089263800 rfl
  have hInt22 : (0 : Int) * 1177595365089263801 ≤ (965053290790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 965053290790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G024082P07LogValue.lo = N3.frac (426676895005) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G024082P07LogValue.hi = N3.frac (426676895105) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (426676895005 : Int) * (2199023255552 : Int) = (426676895005 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.lo) = N3.frac (426676895005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (426676895105 : Int) * (2199023255552 : Int) = (426676895105 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.hi) = N3.frac (426676895105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G024082P07AtanValue.lo = N3.frac (912443808597) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G024082P07AtanValue.hi = N3.frac (912443808599) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((426676895005 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1772346360547 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1772346360547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (735997103180789875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1618474745913461806723728670720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (659331494023856750603 : Int) * (-1772346360547 : Int) * (1618474745913461806723728670720000 : Int) = (-1168563773827198592323704497659841 : Int) * 735997103180789875625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1168563773827198592323704497659841) (1618474745913461806723728670720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (965053290790000000 : Int) * (912443808597 : Int) * (10115467161959136292023304192 : Int) = (6879350782402310491575234375 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G024082Y * q11EdgeS004G024082P07AtanValue.lo) = N3.frac (6879350782402310491575234375) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1618474745913461806723728670720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1618474745913461806723728670720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1168563773827198592323704497659841 : Int) * 10115467161959136292023304192 + (6879350782402310491575234375 : Int) * 1618474745913461806723728670720000) * (1618474745913461806723728670720000 : Int) = (-67867648642828913671666997659841 : Int) * 1618474745913461806723728670720000 * 10115467161959136292023304192 := rfl
  have hBridge57 : ((q11EdgeS004G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P07AtanValue.lo)) = N3.frac (-67867648642828913671666997659841) (1618474745913461806723728670720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((426676895105 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1772346360447 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1772346360447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (735997103180789875625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1618474745913461806723728670720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (659331494023856750603 : Int) * (-1772346360447 : Int) * (1618474745913461806723728670720000 : Int) = (-1168563773761265442921318822599541 : Int) * 735997103180789875625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1168563773761265442921318822599541) (1618474745913461806723728670720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1177595365089263801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (965053290790000000 : Int) * (912443808599 : Int) * (10115467161959136292023304192 : Int) = (6879350782417389449243828125 : Int) * 1177595365089263801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G024082Y * q11EdgeS004G024082P07AtanValue.hi) = N3.frac (6879350782417389449243828125) (10115467161959136292023304192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1618474745913461806723728670720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10115467161959136292023304192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1618474745913461806723728670720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1168563773761265442921318822599541 : Int) * 10115467161959136292023304192 + (6879350782417389449243828125 : Int) * 1618474745913461806723728670720000) * (1618474745913461806723728670720000 : Int) = (-67867648574483131042306322599541 : Int) * 1618474745913461806723728670720000 * 10115467161959136292023304192 := rfl
  have hBridge77 : ((q11EdgeS004G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P07AtanValue.hi)) = N3.frac (-67867648574483131042306322599541) (1618474745913461806723728670720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1618474745913461806723728670720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-46105921036 : Int) * 1618474745913461806723728670720000 ≤ (-67867648642828913671666997659841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1239777649593766551315004610576384 rfl
  have hInt80 : (-67867648642828913671666997659841 : Int) * 1099511627776 < ((-46105921036 : Int)+1) * 1618474745913461806723728670720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378697096319695255408724060143615 rfl
  have hBridge81 : (rdn ((q11EdgeS004G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P07AtanValue.lo))) = N3.frac (-46105921036) 1099511627776 := root129_rdn_cert (-46105921036 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1618474745913461806723728670720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-46105920988 : Int)-1) * 1618474745913461806723728670720000 < (-67867648574483131042306322599541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318447302094082761052417041629183 rfl
  have hInt84 : (-67867648574483131042306322599541 : Int) * 1099511627776 ≤ (-46105920988 : Int) * 1618474745913461806723728670720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1300027443819379045671311629090816 rfl
  have hBridge85 : (rup ((q11EdgeS004G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P07AtanValue.hi))) = N3.frac (-46105920988) 1099511627776 := root129_rup_cert (-46105920988 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G024082P07.g.lo = N3.frac (-11526480259) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-46105921036 : Int) * 274877906944 = (-11526480259 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P07AtanValue.lo))) = q11EdgeS004G024082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G024082P07.g.hi = N3.frac (-11526480247) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-46105920988 : Int) * 274877906944 = (-11526480247 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G024082Y * q11EdgeS004G024082P07AtanValue.hi))) = q11EdgeS004G024082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G024082P07.l.lo = N3.frac (426676895005) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (426676895005 : Int) * 2199023255552 = (426676895005 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.lo) = q11EdgeS004G024082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G024082P07.l.hi = N3.frac (426676895105) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (426676895105 : Int) * 2199023255552 = (426676895105 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G024082P07LogValue.hi) = q11EdgeS004G024082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G024082P07.a.lo = N3.frac (912443808597) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (912443808597 : Int) * 1099511627776 = (912443808597 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G024082P07AtanValue.lo = q11EdgeS004G024082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G024082P07.a.hi = N3.frac (912443808599) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (912443808599 : Int) * 1099511627776 = (912443808599 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G024082P07AtanValue.hi = q11EdgeS004G024082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G024082P07_exact : edge (q11EdgeS004G024082X - pinnedEdge 7) q11EdgeS004G024082Y = q11EdgeS004G024082P07 := by
  rw [q11EdgeS004G024082P07U_exact]
  exact q11EdgeS004G024082P07AtU_exact

end Li2Lean.P0.Q11Data
end
