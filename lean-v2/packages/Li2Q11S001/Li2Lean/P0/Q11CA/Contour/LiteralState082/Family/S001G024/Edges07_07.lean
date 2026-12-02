/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G024.Coordinates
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
def q11EdgeS001G024082P07U : Rat := ((199730315195148238163 : Rat) / 156633026038936450625)
def q11EdgeS001G024082P07LogArgument : Rat := ((40206046753388675810965248173122969614569 : Rat) / 24533904846114144167702729687273062890625)
def q11EdgeS001G024082P07AtanArgument : Rat := ((199730315195148238163 : Rat) / 17715754159375000000)
theorem q11EdgeS001G024082P07U_exact : q11EdgeS001G024082X - pinnedEdge 7 = q11EdgeS001G024082P07U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156633026038936450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 32 - (36 : Int) * 1253064208311491605000) * (156633026038936450625 : Int) = (199730315195148238163 : Int) * 1253064208311491605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G024082X - pinnedEdge 7) = N3.frac (199730315195148238163) (156633026038936450625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082P07U = N3.frac (199730315195148238163) (156633026038936450625) := rfl
  have hInt9 : (156633026038936450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156633026038936450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199730315195148238163 : Int) * 156633026038936450625 = (199730315195148238163 : Int) * 156633026038936450625 := rfl
  have hBridge12 : (q11EdgeS001G024082X - pinnedEdge 7) = q11EdgeS001G024082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082P07LogArgument_exact : q11EdgeS001G024082P07U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082P07LogArgument := by
  have hBridge1 : q11EdgeS001G024082P07U = N3.frac (199730315195148238163) (156633026038936450625) := rfl
  have hInt2 : (156633026038936450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156633026038936450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24533904846114144167702729687273062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199730315195148238163 : Int) * (199730315195148238163 : Int) * (24533904846114144167702729687273062890625 : Int) = (39892198807953263198064857548122969614569 : Int) * 156633026038936450625 * 156633026038936450625 := rfl
  have hBridge6 : (q11EdgeS001G024082P07U * q11EdgeS001G024082P07U) = N3.frac (39892198807953263198064857548122969614569) (24533904846114144167702729687273062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07U ^ 2) = (q11EdgeS001G024082P07U * q11EdgeS001G024082P07U) := pow_two q11EdgeS001G024082P07U
  have hBridge8 : (q11EdgeS001G024082P07U ^ 2) = N3.frac (39892198807953263198064857548122969614569) (24533904846114144167702729687273062890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt10 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28345206655000000 : Int) * (28345206655000000 : Int) * (62806796406052209069318987999419041 : Int) = (803450740314656289025000000000000 : Int) * 250612841662298321 * 250612841662298321 := rfl
  have hBridge14 : (q11EdgeS001G024082Y * q11EdgeS001G024082Y) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G024082Y ^ 2) = (q11EdgeS001G024082Y * q11EdgeS001G024082Y) := pow_two q11EdgeS001G024082Y
  have hBridge16 : (q11EdgeS001G024082Y ^ 2) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := hBridge15.trans hBridge14
  have hInt17 : (24533904846114144167702729687273062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24533904846114144167702729687273062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39892198807953263198064857548122969614569 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 24533904846114144167702729687273062890625) * (24533904846114144167702729687273062890625 : Int) = (40206046753388675810965248173122969614569 : Int) * 24533904846114144167702729687273062890625 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082P07U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (40206046753388675810965248173122969614569) (24533904846114144167702729687273062890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082P07LogArgument = N3.frac (40206046753388675810965248173122969614569) (24533904846114144167702729687273062890625) := rfl
  have hInt23 : (24533904846114144167702729687273062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24533904846114144167702729687273062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40206046753388675810965248173122969614569 : Int) * 24533904846114144167702729687273062890625 = (40206046753388675810965248173122969614569 : Int) * 24533904846114144167702729687273062890625 := rfl
  have hBridge26 : ((q11EdgeS001G024082P07U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082P07AtanArgument_exact : q11EdgeS001G024082P07U / q11EdgeS001G024082Y = q11EdgeS001G024082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G024082P07U = N3.frac (199730315195148238163) (156633026038936450625) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (156633026038936450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17715754159375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199730315195148238163 : Int) * 250612841662298321 * (17715754159375000000 : Int) = (199730315195148238163 : Int) * 156633026038936450625 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082P07U / q11EdgeS001G024082Y) = N3.frac (199730315195148238163) (17715754159375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082P07AtanArgument = N3.frac (199730315195148238163) (17715754159375000000) := rfl
  have hInt10 : (17715754159375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17715754159375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199730315195148238163 : Int) * 17715754159375000000 = (199730315195148238163 : Int) * 17715754159375000000 := rfl
  have hBridge13 : (q11EdgeS001G024082P07U / q11EdgeS001G024082Y) = q11EdgeS001G024082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082P07LogK : Int := 1
def q11EdgeS001G024082P07LogDown : Rat := ((450468608539 : Rat) / 549755813888)
def q11EdgeS001G024082P07LogUp : Rat := ((900937217079 : Rat) / 1099511627776)
def q11EdgeS001G024082P07LogY : Rat := ((-99287205349 : Rat) / 1000224422427)
theorem q11EdgeS001G024082P07LogK_exact : logRed q11EdgeS001G024082P07LogArgument = q11EdgeS001G024082P07LogK := by
  have hBridge1 : q11EdgeS001G024082P07LogArgument = N3.frac (40206046753388675810965248173122969614569) (24533904846114144167702729687273062890625) := rfl
  have hInt2 : (24533904846114144167702729687273062890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-4986966897093562357981341498530768508721 : Int) * 40206046753388675810965248173122969614569 + (8172617668479424114808202496649888738970 : Int) * 24533904846114144167702729687273062890625 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082P07LogArgument.num = (40206046753388675810965248173122969614569 : Int) ∧ q11EdgeS001G024082P07LogArgument.den = (24533904846114144167702729687273062890625 : Nat) := N3.canonical hInt2 (-4986966897093562357981341498530768508721) (8172617668479424114808202496649888738970) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40206046753388675810965248173122969614569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40206046753388675810965248173122969614569 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40206046753388675810965248173122969614569 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24533904846114144167702729687273062890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24533904846114144167702729687273062890625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24533904846114144167702729687273062890625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24533904846114144167702729687273062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24533904846114144167702729687273062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40206046753388675810965248173122969614569 : Int) * 1 * (24533904846114144167702729687273062890625 : Int) = (40206046753388675810965248173122969614569 : Int) * 24533904846114144167702729687273062890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082P07LogArgument / pow2z (0 : Int)) = N3.frac (40206046753388675810965248173122969614569) (24533904846114144167702729687273062890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24533904846114144167702729687273062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24533904846114144167702729687273062890624 rfl
  have hInt41 : (4 : Int) * 24533904846114144167702729687273062890625 < (40206046753388675810965248173122969614569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22482520875709450762084825770276657281206 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G024082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G024082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40206046753388675810965248173122969614569 : Int) - (Nat.log2 24533904846114144167702729687273062890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G024082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G024082P07LogDown_exact : rdn (q11EdgeS001G024082P07LogArgument / pow2z q11EdgeS001G024082P07LogK) = q11EdgeS001G024082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G024082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P07LogArgument = N3.frac (40206046753388675810965248173122969614569) (24533904846114144167702729687273062890625) := rfl
  have hInt10 : (24533904846114144167702729687273062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49067809692228288335405459374546125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40206046753388675810965248173122969614569 : Int) * 1 * (49067809692228288335405459374546125781250 : Int) = (40206046753388675810965248173122969614569 : Int) * 24533904846114144167702729687273062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P07LogArgument / pow2z q11EdgeS001G024082P07LogK) = N3.frac (40206046753388675810965248173122969614569) (49067809692228288335405459374546125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49067809692228288335405459374546125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900937217078 : Int) * 49067809692228288335405459374546125781250 ≤ (40206046753388675810965248173122969614569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27273207351993262926473543623824922481044 rfl
  have hInt18 : (40206046753388675810965248173122969614569 : Int) * 1099511627776 < ((900937217078 : Int)+1) * 49067809692228288335405459374546125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21794602340235025408931915750721203300205 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082P07LogArgument / pow2z q11EdgeS001G024082P07LogK)) = N3.frac (900937217078) 1099511627776 := root129_rdn_cert (900937217078 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P07LogDown = N3.frac (450468608539) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900937217078 : Int) * 549755813888 = (450468608539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082P07LogArgument / pow2z q11EdgeS001G024082P07LogK)) = q11EdgeS001G024082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P07LogUp_exact : rup (q11EdgeS001G024082P07LogArgument / pow2z q11EdgeS001G024082P07LogK) = q11EdgeS001G024082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G024082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P07LogArgument = N3.frac (40206046753388675810965248173122969614569) (24533904846114144167702729687273062890625) := rfl
  have hInt10 : (24533904846114144167702729687273062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49067809692228288335405459374546125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40206046753388675810965248173122969614569 : Int) * 1 * (49067809692228288335405459374546125781250 : Int) = (40206046753388675810965248173122969614569 : Int) * 24533904846114144167702729687273062890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P07LogArgument / pow2z q11EdgeS001G024082P07LogK) = N3.frac (40206046753388675810965248173122969614569) (49067809692228288335405459374546125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49067809692228288335405459374546125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900937217079 : Int)-1) * 49067809692228288335405459374546125781250 < (40206046753388675810965248173122969614569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27273207351993262926473543623824922481043 rfl
  have hInt18 : (40206046753388675810965248173122969614569 : Int) * 1099511627776 ≤ (900937217079 : Int) * 49067809692228288335405459374546125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21794602340235025408931915750721203300206 rfl
  have hBridge19 : (rup (q11EdgeS001G024082P07LogArgument / pow2z q11EdgeS001G024082P07LogK)) = N3.frac (900937217079) 1099511627776 := root129_rup_cert (900937217079 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P07LogUp = N3.frac (900937217079) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900937217079 : Int) * 1099511627776 = (900937217079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082P07LogArgument / pow2z q11EdgeS001G024082P07LogK)) = q11EdgeS001G024082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P07LogY_exact : logCoordinate q11EdgeS001G024082P07LogDown = q11EdgeS001G024082P07LogY := by
  have hBridge1 : q11EdgeS001G024082P07LogDown = N3.frac (450468608539) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((450468608539 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-99287205349 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082P07LogDown - (1 : Rat)) = N3.frac (-99287205349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((450468608539 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000224422427 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082P07LogDown + (1 : Rat)) = N3.frac (1000224422427) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-99287205349 : Int) * 549755813888 * (1000224422427 : Int) = (-99287205349 : Int) * 549755813888 * (1000224422427 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082P07LogDown - (1 : Rat)) / (q11EdgeS001G024082P07LogDown + (1 : Rat))) = N3.frac (-99287205349) (1000224422427) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082P07LogDown = ((q11EdgeS001G024082P07LogDown - (1 : Rat)) / (q11EdgeS001G024082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082P07LogDown = N3.frac (-99287205349) (1000224422427) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt23 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-99287205349 : Int) * 1000224422427 = (-99287205349 : Int) * 1000224422427 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082P07LogDown = q11EdgeS001G024082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082P07LogH0 : Rat := ((129046607355894784772370159760430580086886458923678168848055797302066550073269098012546311217870788484698339990295433434596 : Rat) / 128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955)
def q11EdgeS001G024082P07LogH1 : Rat := ((43109799054537306128078400629638212154946888708455250959949931164841213080515178278104056112870841 : Rat) / 128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395)
def q11EdgeS001G024082P07LogH2 : Rat := ((25883535979250487312459860636733526420668248475269454653433968332766860576 : Rat) / 128506235584584137247169325335693575149813920849715097202008726035790898755)
def q11EdgeS001G024082P07LogH3 : Rat := ((3698312085680784509752334907105036900836026589165 : Rat) / 25689715126608083946893762143308848035596342651519)
def q11EdgeS001G024082P07LogH4 : Rat := ((410876273693622725710364 : Rat) / 3668312615804561048757873)
def q11EdgeS001G024082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P07LogP1 : Rat := ((9857949146014494211801 : Rat) / 1000448895219425740570329)
def q11EdgeS001G024082P07LogP2 : Rat := ((97179161365407895721691432226067732247663601 : Rat) / 1000897991945769504424432291297747326062195168241)
def q11EdgeS001G024082P07LogP3 : Rat := ((957987230792527494918778886383829197417663718597804140020292355401 : Rat) / 1001347290269486783744176561057352533634913668958818939236431631447721289)
def q11EdgeS001G024082P07LogP4 : Rat := ((9443789403683986591541856024989768797364857595435187099784255283534585215383123260287201 : Rat) / 1001796790281073675749439738850120414387196949555240843067030722596503306333623986084526295034081)
def q11EdgeS001G024082P07LogP5 : Rat := ((93096395687187285157786525616132697711103194641138943465330857329158088102934889592581395004575838343383459001 : Rat) / 1002246492071066900925518444501746876889709928164579105904216339263821304379369642616202972691586642987408345965432382649)
def q11EdgeS001G024082P07LogP6 : Rat := ((917739534361535339740259950900893592830470031673633661813897001649877685859989485454768207400314477026919389974550099967720493870801 : Rat) / 1002696395730043821258717632005379572660406083191232838564452198179182413698099865249129538394990414950219794758742340922415852383839070623821521)
theorem q11EdgeS001G024082P07LogH6_exact : hsum (q11EdgeS001G024082P07LogY ^ 2) 6 0 = q11EdgeS001G024082P07LogH6 := by
  have hBridge1 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt2 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge6 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge8 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082P07LogH5_exact : hsum (q11EdgeS001G024082P07LogY ^ 2) 5 1 = q11EdgeS001G024082P07LogH5 := by
  have hBridge1 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt2 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge6 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge8 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9857949146014494211801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1000448895219425740570329 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH6)) = q11EdgeS001G024082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P07LogY ^ 2) 5 0 q11EdgeS001G024082P07LogH6 q11EdgeS001G024082P07LogH5 q11EdgeS001G024082P07LogH6_exact hBridge32
theorem q11EdgeS001G024082P07LogH4_exact : hsum (q11EdgeS001G024082P07LogY ^ 2) 4 2 = q11EdgeS001G024082P07LogH4 := by
  have hBridge1 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt2 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge6 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge8 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P07LogH4 = N3.frac (410876273693622725710364) (3668312615804561048757873) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11004937847413683146273619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9857949146014494211801 : Int) * (1 : Int) * (11004937847413683146273619 : Int) = (9857949146014494211801 : Int) * 1000448895219425740570329 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH5) = N3.frac (9857949146014494211801) (11004937847413683146273619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11004937847413683146273619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3668312615804561048757873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11004937847413683146273619 + (9857949146014494211801 : Int) * 9) * (3668312615804561048757873 : Int) = (410876273693622725710364 : Int) * 9 * 11004937847413683146273619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH5)) = N3.frac (410876273693622725710364) (3668312615804561048757873) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3668312615804561048757873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3668312615804561048757873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (410876273693622725710364 : Int) * 3668312615804561048757873 = (410876273693622725710364 : Int) * 3668312615804561048757873 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH5)) = q11EdgeS001G024082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P07LogY ^ 2) 4 1 q11EdgeS001G024082P07LogH5 q11EdgeS001G024082P07LogH4 q11EdgeS001G024082P07LogH5_exact hBridge32
theorem q11EdgeS001G024082P07LogH3_exact : hsum (q11EdgeS001G024082P07LogY ^ 2) 3 3 = q11EdgeS001G024082P07LogH3 := by
  have hBridge1 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt2 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge6 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge8 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P07LogH3 = N3.frac (3698312085680784509752334907105036900836026589165) (25689715126608083946893762143308848035596342651519) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P07LogH4 = N3.frac (410876273693622725710364) (3668312615804561048757873) := rfl
  have hInt19 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3668312615804561048757873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3669959303801154849556251734758406862228048950217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9857949146014494211801 : Int) * (410876273693622725710364 : Int) * (3669959303801154849556251734758406862228048950217 : Int) = (4050397411375665742297596049518576943996805564 : Int) * 1000448895219425740570329 * 3668312615804561048757873 := rfl
  have hBridge23 : ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH4) = N3.frac (4050397411375665742297596049518576943996805564) (3669959303801154849556251734758406862228048950217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3669959303801154849556251734758406862228048950217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25689715126608083946893762143308848035596342651519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3669959303801154849556251734758406862228048950217 + (4050397411375665742297596049518576943996805564 : Int) * 7) * (25689715126608083946893762143308848035596342651519 : Int) = (3698312085680784509752334907105036900836026589165 : Int) * 7 * 3669959303801154849556251734758406862228048950217 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH4)) = N3.frac (3698312085680784509752334907105036900836026589165) (25689715126608083946893762143308848035596342651519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25689715126608083946893762143308848035596342651519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25689715126608083946893762143308848035596342651519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3698312085680784509752334907105036900836026589165 : Int) * 25689715126608083946893762143308848035596342651519 = (3698312085680784509752334907105036900836026589165 : Int) * 25689715126608083946893762143308848035596342651519 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH4)) = q11EdgeS001G024082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P07LogY ^ 2) 3 2 q11EdgeS001G024082P07LogH4 q11EdgeS001G024082P07LogH3 q11EdgeS001G024082P07LogH4_exact hBridge32
theorem q11EdgeS001G024082P07LogH2_exact : hsum (q11EdgeS001G024082P07LogY ^ 2) 2 4 = q11EdgeS001G024082P07LogH2 := by
  have hBridge1 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt2 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge6 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge8 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P07LogH2 = N3.frac (25883535979250487312459860636733526420668248475269454653433968332766860576) (128506235584584137247169325335693575149813920849715097202008726035790898755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P07LogH3 = N3.frac (3698312085680784509752334907105036900836026589165) (25689715126608083946893762143308848035596342651519) := rfl
  have hInt19 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25689715126608083946893762143308848035596342651519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25701247116916827449433865067138715029962784169943019440401745207158179751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9857949146014494211801 : Int) * (3698312085680784509752334907105036900836026589165 : Int) * (25701247116916827449433865067138715029962784169943019440401745207158179751 : Int) = (36457772466731972605199113918962278141092861065287042606444625121736165 : Int) * 1000448895219425740570329 * 25689715126608083946893762143308848035596342651519 := rfl
  have hBridge23 : ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH3) = N3.frac (36457772466731972605199113918962278141092861065287042606444625121736165) (25701247116916827449433865067138715029962784169943019440401745207158179751) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25701247116916827449433865067138715029962784169943019440401745207158179751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128506235584584137247169325335693575149813920849715097202008726035790898755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25701247116916827449433865067138715029962784169943019440401745207158179751 + (36457772466731972605199113918962278141092861065287042606444625121736165 : Int) * 5) * (128506235584584137247169325335693575149813920849715097202008726035790898755 : Int) = (25883535979250487312459860636733526420668248475269454653433968332766860576 : Int) * 5 * 25701247116916827449433865067138715029962784169943019440401745207158179751 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH3)) = N3.frac (25883535979250487312459860636733526420668248475269454653433968332766860576) (128506235584584137247169325335693575149813920849715097202008726035790898755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128506235584584137247169325335693575149813920849715097202008726035790898755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128506235584584137247169325335693575149813920849715097202008726035790898755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (25883535979250487312459860636733526420668248475269454653433968332766860576 : Int) * 128506235584584137247169325335693575149813920849715097202008726035790898755 = (25883535979250487312459860636733526420668248475269454653433968332766860576 : Int) * 128506235584584137247169325335693575149813920849715097202008726035790898755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH3)) = q11EdgeS001G024082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P07LogY ^ 2) 2 3 q11EdgeS001G024082P07LogH3 q11EdgeS001G024082P07LogH2 q11EdgeS001G024082P07LogH3_exact hBridge32
theorem q11EdgeS001G024082P07LogH1_exact : hsum (q11EdgeS001G024082P07LogY ^ 2) 1 5 = q11EdgeS001G024082P07LogH1 := by
  have hBridge1 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt2 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge6 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge8 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P07LogH1 = N3.frac (43109799054537306128078400629638212154946888708455250959949931164841213080515178278104056112870841) (128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P07LogH2 = N3.frac (25883535979250487312459860636733526420668248475269454653433968332766860576) (128506235584584137247169325335693575149813920849715097202008726035790898755) := rfl
  have hInt19 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128506235584584137247169325335693575149813920849715097202008726035790898755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9857949146014494211801 : Int) * (25883535979250487312459860636733526420668248475269454653433968332766860576 : Int) * (128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395 : Int) = (255158581402487776574589578827505539494574755258837117638061364879682754021263317821542380857376 : Int) * 1000448895219425740570329 * 128506235584584137247169325335693575149813920849715097202008726035790898755 := rfl
  have hBridge23 : ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH2) = N3.frac (255158581402487776574589578827505539494574755258837117638061364879682754021263317821542380857376) (128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395 + (255158581402487776574589578827505539494574755258837117638061364879682754021263317821542380857376 : Int) * 3) * (128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395 : Int) = (43109799054537306128078400629638212154946888708455250959949931164841213080515178278104056112870841 : Int) * 3 * 128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH2)) = N3.frac (43109799054537306128078400629638212154946888708455250959949931164841213080515178278104056112870841) (128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43109799054537306128078400629638212154946888708455250959949931164841213080515178278104056112870841 : Int) * 128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395 = (43109799054537306128078400629638212154946888708455250959949931164841213080515178278104056112870841 : Int) * 128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH2)) = q11EdgeS001G024082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P07LogY ^ 2) 1 4 q11EdgeS001G024082P07LogH2 q11EdgeS001G024082P07LogH1 q11EdgeS001G024082P07LogH2_exact hBridge32
theorem q11EdgeS001G024082P07LogH0_exact : hsum (q11EdgeS001G024082P07LogY ^ 2) 0 6 = q11EdgeS001G024082P07LogH0 := by
  have hBridge1 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt2 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge6 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge8 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P07LogH0 = N3.frac (129046607355894784772370159760430580086886458923678168848055797302066550073269098012546311217870788484698339990295433434596) (128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P07LogH1 = N3.frac (43109799054537306128078400629638212154946888708455250959949931164841213080515178278104056112870841) (128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395) := rfl
  have hInt19 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9857949146014494211801 : Int) * (43109799054537306128078400629638212154946888708455250959949931164841213080515178278104056112870841 : Int) * (128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955 : Int) = (424974206774532486928626049373064219373684809223850257014700429876149344583327210133596389117169301314268924731610994641 : Int) * 1000448895219425740570329 * 128563921419404455054511433152432119846356941859589241526935609399884590979481744880847541196040395 := rfl
  have hBridge23 : ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH1) = N3.frac (424974206774532486928626049373064219373684809223850257014700429876149344583327210133596389117169301314268924731610994641) (128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955 + (424974206774532486928626049373064219373684809223850257014700429876149344583327210133596389117169301314268924731610994641 : Int) * 1) * (128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955 : Int) = (129046607355894784772370159760430580086886458923678168848055797302066550073269098012546311217870788484698339990295433434596 : Int) * 1 * 128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH1)) = N3.frac (129046607355894784772370159760430580086886458923678168848055797302066550073269098012546311217870788484698339990295433434596) (128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129046607355894784772370159760430580086886458923678168848055797302066550073269098012546311217870788484698339990295433434596 : Int) * 128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955 = (129046607355894784772370159760430580086886458923678168848055797302066550073269098012546311217870788484698339990295433434596 : Int) * 128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P07LogY ^ 2) * q11EdgeS001G024082P07LogH1)) = q11EdgeS001G024082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P07LogY ^ 2) 0 5 q11EdgeS001G024082P07LogH1 q11EdgeS001G024082P07LogH0 q11EdgeS001G024082P07LogH1_exact hBridge32
theorem q11EdgeS001G024082P07LogP0_exact : (q11EdgeS001G024082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P07LogP0 := by
  have hBridge1 : q11EdgeS001G024082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082P07LogP1_exact : (q11EdgeS001G024082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P07LogP1 := by
  have hBridge1 : q11EdgeS001G024082P07LogP1 = N3.frac (9857949146014494211801) (1000448895219425740570329) := rfl
  have hBridge2 : q11EdgeS001G024082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt4 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge8 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge10 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9857949146014494211801 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1 * 1000448895219425740570329 := rfl
  have hBridge15 : (q11EdgeS001G024082P07LogP0 * (q11EdgeS001G024082P07LogY ^ 2)) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9857949146014494211801 : Int) * 1000448895219425740570329 = (9857949146014494211801 : Int) * 1000448895219425740570329 := rfl
  have hBridge19 : (q11EdgeS001G024082P07LogP0 * (q11EdgeS001G024082P07LogY ^ 2)) = q11EdgeS001G024082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P07LogY ^ 2) 0 q11EdgeS001G024082P07LogP0 q11EdgeS001G024082P07LogP1 q11EdgeS001G024082P07LogP0_exact hBridge19
theorem q11EdgeS001G024082P07LogP2_exact : (q11EdgeS001G024082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P07LogP2 := by
  have hBridge1 : q11EdgeS001G024082P07LogP2 = N3.frac (97179161365407895721691432226067732247663601) (1000897991945769504424432291297747326062195168241) := rfl
  have hBridge2 : q11EdgeS001G024082P07LogP1 = N3.frac (9857949146014494211801) (1000448895219425740570329) := rfl
  have hBridge3 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt4 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge8 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge10 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge9.trans hBridge8
  have hInt11 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000897991945769504424432291297747326062195168241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9857949146014494211801 : Int) * (9857949146014494211801 : Int) * (1000897991945769504424432291297747326062195168241 : Int) = (97179161365407895721691432226067732247663601 : Int) * 1000448895219425740570329 * 1000448895219425740570329 := rfl
  have hBridge15 : (q11EdgeS001G024082P07LogP1 * (q11EdgeS001G024082P07LogY ^ 2)) = N3.frac (97179161365407895721691432226067732247663601) (1000897991945769504424432291297747326062195168241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000897991945769504424432291297747326062195168241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000897991945769504424432291297747326062195168241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97179161365407895721691432226067732247663601 : Int) * 1000897991945769504424432291297747326062195168241 = (97179161365407895721691432226067732247663601 : Int) * 1000897991945769504424432291297747326062195168241 := rfl
  have hBridge19 : (q11EdgeS001G024082P07LogP1 * (q11EdgeS001G024082P07LogY ^ 2)) = q11EdgeS001G024082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P07LogY ^ 2) 1 q11EdgeS001G024082P07LogP1 q11EdgeS001G024082P07LogP2 q11EdgeS001G024082P07LogP1_exact hBridge19
theorem q11EdgeS001G024082P07LogP3_exact : (q11EdgeS001G024082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P07LogP3 := by
  have hBridge1 : q11EdgeS001G024082P07LogP3 = N3.frac (957987230792527494918778886383829197417663718597804140020292355401) (1001347290269486783744176561057352533634913668958818939236431631447721289) := rfl
  have hBridge2 : q11EdgeS001G024082P07LogP2 = N3.frac (97179161365407895721691432226067732247663601) (1000897991945769504424432291297747326062195168241) := rfl
  have hBridge3 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt4 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge8 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge10 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge9.trans hBridge8
  have hInt11 : (1000897991945769504424432291297747326062195168241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001347290269486783744176561057352533634913668958818939236431631447721289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97179161365407895721691432226067732247663601 : Int) * (9857949146014494211801 : Int) * (1001347290269486783744176561057352533634913668958818939236431631447721289 : Int) = (957987230792527494918778886383829197417663718597804140020292355401 : Int) * 1000897991945769504424432291297747326062195168241 * 1000448895219425740570329 := rfl
  have hBridge15 : (q11EdgeS001G024082P07LogP2 * (q11EdgeS001G024082P07LogY ^ 2)) = N3.frac (957987230792527494918778886383829197417663718597804140020292355401) (1001347290269486783744176561057352533634913668958818939236431631447721289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001347290269486783744176561057352533634913668958818939236431631447721289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001347290269486783744176561057352533634913668958818939236431631447721289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (957987230792527494918778886383829197417663718597804140020292355401 : Int) * 1001347290269486783744176561057352533634913668958818939236431631447721289 = (957987230792527494918778886383829197417663718597804140020292355401 : Int) * 1001347290269486783744176561057352533634913668958818939236431631447721289 := rfl
  have hBridge19 : (q11EdgeS001G024082P07LogP2 * (q11EdgeS001G024082P07LogY ^ 2)) = q11EdgeS001G024082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P07LogY ^ 2) 2 q11EdgeS001G024082P07LogP2 q11EdgeS001G024082P07LogP3 q11EdgeS001G024082P07LogP2_exact hBridge19
theorem q11EdgeS001G024082P07LogP4_exact : (q11EdgeS001G024082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P07LogP4 := by
  have hBridge1 : q11EdgeS001G024082P07LogP4 = N3.frac (9443789403683986591541856024989768797364857595435187099784255283534585215383123260287201) (1001796790281073675749439738850120414387196949555240843067030722596503306333623986084526295034081) := rfl
  have hBridge2 : q11EdgeS001G024082P07LogP3 = N3.frac (957987230792527494918778886383829197417663718597804140020292355401) (1001347290269486783744176561057352533634913668958818939236431631447721289) := rfl
  have hBridge3 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt4 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge8 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge10 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge9.trans hBridge8
  have hInt11 : (1001347290269486783744176561057352533634913668958818939236431631447721289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001796790281073675749439738850120414387196949555240843067030722596503306333623986084526295034081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (957987230792527494918778886383829197417663718597804140020292355401 : Int) * (9857949146014494211801 : Int) * (1001796790281073675749439738850120414387196949555240843067030722596503306333623986084526295034081 : Int) = (9443789403683986591541856024989768797364857595435187099784255283534585215383123260287201 : Int) * 1001347290269486783744176561057352533634913668958818939236431631447721289 * 1000448895219425740570329 := rfl
  have hBridge15 : (q11EdgeS001G024082P07LogP3 * (q11EdgeS001G024082P07LogY ^ 2)) = N3.frac (9443789403683986591541856024989768797364857595435187099784255283534585215383123260287201) (1001796790281073675749439738850120414387196949555240843067030722596503306333623986084526295034081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001796790281073675749439738850120414387196949555240843067030722596503306333623986084526295034081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001796790281073675749439738850120414387196949555240843067030722596503306333623986084526295034081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9443789403683986591541856024989768797364857595435187099784255283534585215383123260287201 : Int) * 1001796790281073675749439738850120414387196949555240843067030722596503306333623986084526295034081 = (9443789403683986591541856024989768797364857595435187099784255283534585215383123260287201 : Int) * 1001796790281073675749439738850120414387196949555240843067030722596503306333623986084526295034081 := rfl
  have hBridge19 : (q11EdgeS001G024082P07LogP3 * (q11EdgeS001G024082P07LogY ^ 2)) = q11EdgeS001G024082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P07LogY ^ 2) 3 q11EdgeS001G024082P07LogP3 q11EdgeS001G024082P07LogP4 q11EdgeS001G024082P07LogP3_exact hBridge19
theorem q11EdgeS001G024082P07LogP5_exact : (q11EdgeS001G024082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P07LogP5 := by
  have hBridge1 : q11EdgeS001G024082P07LogP5 = N3.frac (93096395687187285157786525616132697711103194641138943465330857329158088102934889592581395004575838343383459001) (1002246492071066900925518444501746876889709928164579105904216339263821304379369642616202972691586642987408345965432382649) := rfl
  have hBridge2 : q11EdgeS001G024082P07LogP4 = N3.frac (9443789403683986591541856024989768797364857595435187099784255283534585215383123260287201) (1001796790281073675749439738850120414387196949555240843067030722596503306333623986084526295034081) := rfl
  have hBridge3 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt4 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge8 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge10 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge9.trans hBridge8
  have hInt11 : (1001796790281073675749439738850120414387196949555240843067030722596503306333623986084526295034081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002246492071066900925518444501746876889709928164579105904216339263821304379369642616202972691586642987408345965432382649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9443789403683986591541856024989768797364857595435187099784255283534585215383123260287201 : Int) * (9857949146014494211801 : Int) * (1002246492071066900925518444501746876889709928164579105904216339263821304379369642616202972691586642987408345965432382649 : Int) = (93096395687187285157786525616132697711103194641138943465330857329158088102934889592581395004575838343383459001 : Int) * 1001796790281073675749439738850120414387196949555240843067030722596503306333623986084526295034081 * 1000448895219425740570329 := rfl
  have hBridge15 : (q11EdgeS001G024082P07LogP4 * (q11EdgeS001G024082P07LogY ^ 2)) = N3.frac (93096395687187285157786525616132697711103194641138943465330857329158088102934889592581395004575838343383459001) (1002246492071066900925518444501746876889709928164579105904216339263821304379369642616202972691586642987408345965432382649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002246492071066900925518444501746876889709928164579105904216339263821304379369642616202972691586642987408345965432382649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002246492071066900925518444501746876889709928164579105904216339263821304379369642616202972691586642987408345965432382649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93096395687187285157786525616132697711103194641138943465330857329158088102934889592581395004575838343383459001 : Int) * 1002246492071066900925518444501746876889709928164579105904216339263821304379369642616202972691586642987408345965432382649 = (93096395687187285157786525616132697711103194641138943465330857329158088102934889592581395004575838343383459001 : Int) * 1002246492071066900925518444501746876889709928164579105904216339263821304379369642616202972691586642987408345965432382649 := rfl
  have hBridge19 : (q11EdgeS001G024082P07LogP4 * (q11EdgeS001G024082P07LogY ^ 2)) = q11EdgeS001G024082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P07LogY ^ 2) 4 q11EdgeS001G024082P07LogP4 q11EdgeS001G024082P07LogP5 q11EdgeS001G024082P07LogP4_exact hBridge19
theorem q11EdgeS001G024082P07LogP6_exact : (q11EdgeS001G024082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P07LogP6 := by
  have hBridge1 : q11EdgeS001G024082P07LogP6 = N3.frac (917739534361535339740259950900893592830470031673633661813897001649877685859989485454768207400314477026919389974550099967720493870801) (1002696395730043821258717632005379572660406083191232838564452198179182413698099865249129538394990414950219794758742340922415852383839070623821521) := rfl
  have hBridge2 : q11EdgeS001G024082P07LogP5 = N3.frac (93096395687187285157786525616132697711103194641138943465330857329158088102934889592581395004575838343383459001) (1002246492071066900925518444501746876889709928164579105904216339263821304379369642616202972691586642987408345965432382649) := rfl
  have hBridge3 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hInt4 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge8 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge10 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge9.trans hBridge8
  have hInt11 : (1002246492071066900925518444501746876889709928164579105904216339263821304379369642616202972691586642987408345965432382649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002696395730043821258717632005379572660406083191232838564452198179182413698099865249129538394990414950219794758742340922415852383839070623821521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93096395687187285157786525616132697711103194641138943465330857329158088102934889592581395004575838343383459001 : Int) * (9857949146014494211801 : Int) * (1002696395730043821258717632005379572660406083191232838564452198179182413698099865249129538394990414950219794758742340922415852383839070623821521 : Int) = (917739534361535339740259950900893592830470031673633661813897001649877685859989485454768207400314477026919389974550099967720493870801 : Int) * 1002246492071066900925518444501746876889709928164579105904216339263821304379369642616202972691586642987408345965432382649 * 1000448895219425740570329 := rfl
  have hBridge15 : (q11EdgeS001G024082P07LogP5 * (q11EdgeS001G024082P07LogY ^ 2)) = N3.frac (917739534361535339740259950900893592830470031673633661813897001649877685859989485454768207400314477026919389974550099967720493870801) (1002696395730043821258717632005379572660406083191232838564452198179182413698099865249129538394990414950219794758742340922415852383839070623821521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002696395730043821258717632005379572660406083191232838564452198179182413698099865249129538394990414950219794758742340922415852383839070623821521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002696395730043821258717632005379572660406083191232838564452198179182413698099865249129538394990414950219794758742340922415852383839070623821521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (917739534361535339740259950900893592830470031673633661813897001649877685859989485454768207400314477026919389974550099967720493870801 : Int) * 1002696395730043821258717632005379572660406083191232838564452198179182413698099865249129538394990414950219794758742340922415852383839070623821521 = (917739534361535339740259950900893592830470031673633661813897001649877685859989485454768207400314477026919389974550099967720493870801 : Int) * 1002696395730043821258717632005379572660406083191232838564452198179182413698099865249129538394990414950219794758742340922415852383839070623821521 := rfl
  have hBridge19 : (q11EdgeS001G024082P07LogP5 * (q11EdgeS001G024082P07LogY ^ 2)) = q11EdgeS001G024082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P07LogY ^ 2) 5 q11EdgeS001G024082P07LogP5 q11EdgeS001G024082P07LogP6 q11EdgeS001G024082P07LogP5_exact hBridge19
def q11EdgeS001G024082P07LogPositive : QI := ⟨((543116268789 : Rat) / 1099511627776), ((543116268791 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G024082P07LogPositive_exact : logPos q11EdgeS001G024082P07LogArgument q11EdgeS001G024082P07LogK = q11EdgeS001G024082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082P07LogArgument q11EdgeS001G024082P07LogK q11EdgeS001G024082P07LogDown q11EdgeS001G024082P07LogUp q11EdgeS001G024082P07LogY q11EdgeS001G024082P07LogH0 q11EdgeS001G024082P07LogP6 q11EdgeS001G024082P07LogPositive
    q11EdgeS001G024082P07LogDown_exact q11EdgeS001G024082P07LogUp_exact q11EdgeS001G024082P07LogY_exact q11EdgeS001G024082P07LogH0_exact q11EdgeS001G024082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P07LogDown = N3.frac (450468608539) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G024082P07LogUp = N3.frac (900937217079) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082P07LogY = N3.frac (-99287205349) (1000224422427) := rfl
  have hBridge7 : q11EdgeS001G024082P07LogH0 = N3.frac (129046607355894784772370159760430580086886458923678168848055797302066550073269098012546311217870788484698339990295433434596) (128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955) := rfl
  have hBridge8 : q11EdgeS001G024082P07LogP6 = N3.frac (917739534361535339740259950900893592830470031673633661813897001649877685859989485454768207400314477026919389974550099967720493870801) (1002696395730043821258717632005379572660406083191232838564452198179182413698099865249129538394990414950219794758742340922415852383839070623821521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (450468608539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450468608538 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000224422427 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000224422426 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-99287205349 : Int) * 1 < (0 : Int) * 1000224422427 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99287205348 rfl
  have hBridge16 : q11EdgeS001G024082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G024082P07LogY) = N3.frac (99287205349) (1000224422427) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-99287205349) (1000224422427))
  have hInt18 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-99287205349 : Int) * (129046607355894784772370159760430580086886458923678168848055797302066550073269098012546311217870788484698339990295433434596 : Int) * (128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785 : Int) = (-12812677004136499421332474273573807649745886109202687868805210726140201739188659930107693380261199254828788626935881366597693412854004 : Int) * 1000224422427 * 128621633149120252285441533711057515867512774114454318591041096872190400728685770802412714828753619183384071065563822439955 := rfl
  have hBridge22 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogH0) = N3.frac (-12812677004136499421332474273573807649745886109202687868805210726140201739188659930107693380261199254828788626935881366597693412854004) (128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12812677004136499421332474273573807649745886109202687868805210726140201739188659930107693380261199254828788626935881366597693412854004 : Int) * (128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785 : Int) = (-25625354008272998842664948547147615299491772218405375737610421452280403478377319860215386760522398509657577253871762733195386825708008 : Int) * 1 * 128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogH0)) = N3.frac (-25625354008272998842664948547147615299491772218405375737610421452280403478377319860215386760522398509657577253871762733195386825708008) (128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1002696395730043821258717632005379572660406083191232838564452198179182413698099865249129538394990414950219794758742340922415852383839070623821521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1002921423288717710129900867611261912821158754371228178943204931737423270796257710866177121005634408383784660169265539758033322368134325523628343429757651467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99287205349 : Int) * (917739534361535339740259950900893592830470031673633661813897001649877685859989485454768207400314477026919389974550099967720493870801 : Int) * (1002921423288717710129900867611261912821158754371228178943204931737423270796257710866177121005634408383784660169265539758033322368134325523628343429757651467 : Int) = (91119793605049400883711670067737679698957272178970599529515211424746797596713689705328419659351644927749288473272967659383542946385914762114549 : Int) * 1000224422427 * 1002696395730043821258717632005379572660406083191232838564452198179182413698099865249129538394990414950219794758742340922415852383839070623821521 := rfl
  have hBridge32 : ((-q11EdgeS001G024082P07LogY) * q11EdgeS001G024082P07LogP6) = N3.frac (91119793605049400883711670067737679698957272178970599529515211424746797596713689705328419659351644927749288473272967659383542946385914762114549) (1002921423288717710129900867611261912821158754371228178943204931737423270796257710866177121005634408383784660169265539758033322368134325523628343429757651467) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000224422427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-99287205349 : Int) * (-99287205349 : Int) * (1000448895219425740570329 : Int) = (9857949146014494211801 : Int) * 1000224422427 * 1000224422427 := rfl
  have hBridge37 : (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) = N3.frac (9857949146014494211801) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G024082P07LogY ^ 2) = (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogY) := pow_two q11EdgeS001G024082P07LogY
  have hBridge39 : (q11EdgeS001G024082P07LogY ^ 2) = N3.frac (9857949146014494211801) (1000448895219425740570329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1000448895219425740570329 - (9857949146014494211801 : Int) * 1) * (1000448895219425740570329 : Int) = (990590946073411246358528 : Int) * 1 * 1000448895219425740570329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G024082P07LogY ^ 2)) = N3.frac (990590946073411246358528) (1000448895219425740570329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1002921423288717710129900867611261912821158754371228178943204931737423270796257710866177121005634408383784660169265539758033322368134325523628343429757651467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1000448895219425740570329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (993039111023221907737980212157303411909201263340980260401065816931592873246782787516142448483993424848435243114808043602182055514242856026076994009714130944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (990590946073411246358528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (91119793605049400883711670067737679698957272178970599529515211424746797596713689705328419659351644927749288473272967659383542946385914762114549 : Int) * 1000448895219425740570329 * (993039111023221907737980212157303411909201263340980260401065816931592873246782787516142448483993424848435243114808043602182055514242856026076994009714130944 : Int) = (91119793605049400883711670067737679698957272178970599529515211424746797596713689705328419659351644927749288473272967659383542946385914762114549 : Int) * 1002921423288717710129900867611261912821158754371228178943204931737423270796257710866177121005634408383784660169265539758033322368134325523628343429757651467 * (990590946073411246358528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G024082P07LogY) * q11EdgeS001G024082P07LogP6) / ((1 : Rat) - (q11EdgeS001G024082P07LogY ^ 2))) = N3.frac (91119793605049400883711670067737679698957272178970599529515211424746797596713689705328419659351644927749288473272967659383542946385914762114549) (993039111023221907737980212157303411909201263340980260401065816931592873246782787516142448483993424848435243114808043602182055514242856026076994009714130944) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (993039111023221907737980212157303411909201263340980260401065816931592873246782787516142448483993424848435243114808043602182055514242856026076994009714130944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (496519555511610953868990106078651705954600631670490130200532908465796436623391393758071224241996712424217621557404021801091027757121428013038497004857065472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (91119793605049400883711670067737679698957272178970599529515211424746797596713689705328419659351644927749288473272967659383542946385914762114549 : Int) * (496519555511610953868990106078651705954600631670490130200532908465796436623391393758071224241996712424217621557404021801091027757121428013038497004857065472 : Int) = (91119793605049400883711670067737679698957272178970599529515211424746797596713689705328419659351644927749288473272967659383542946385914762114549 : Int) * 1 * 993039111023221907737980212157303411909201263340980260401065816931592873246782787516142448483993424848435243114808043602182055514242856026076994009714130944 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G024082P07LogY) * q11EdgeS001G024082P07LogP6) / ((1 : Rat) - (q11EdgeS001G024082P07LogY ^ 2)))) = N3.frac (91119793605049400883711670067737679698957272178970599529515211424746797596713689705328419659351644927749288473272967659383542946385914762114549) (496519555511610953868990106078651705954600631670490130200532908465796436623391393758071224241996712424217621557404021801091027757121428013038497004857065472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G024082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G024082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G024082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G024082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((900937217079 : Int) * 549755813888 - (450468608539 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G024082P07LogUp - q11EdgeS001G024082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900937217078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450468608539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (900937217078 : Int) = (1 : Int) * 1099511627776 * (450468608539 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G024082P07LogUp - q11EdgeS001G024082P07LogDown) / q11EdgeS001G024082P07LogDown) = N3.frac (1) (900937217078) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (496519555511610953868990106078651705954600631670490130200532908465796436623391393758071224241996712424217621557404021801091027757121428013038497004857065472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25625354008272998842664948547147615299491772218405375737610421452280403478377319860215386760522398509657577253871762733195386825708008 : Int) * 496519555511610953868990106078651705954600631670490130200532908465796436623391393758071224241996712424217621557404021801091027757121428013038497004857065472 - (91119793605049400883711670067737679698957272178970599529515211424746797596713689705328419659351644927749288473272967659383542946385914762114549 : Int) * 128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785) * (191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720 : Int) = (-38076365505816927509445241945492692098379983234918289769992599743503460445536281969748158783891120390332617370237171297535300276524473197079138598141527139701 : Int) * 128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785 * 496519555511610953868990106078651705954600631670490130200532908465796436623391393758071224241996712424217621557404021801091027757121428013038497004857065472 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P07LogY) * q11EdgeS001G024082P07LogP6) / ((1 : Rat) - (q11EdgeS001G024082P07LogY ^ 2))))) = N3.frac (-38076365505816927509445241945492692098379983234918289769992599743503460445536281969748158783891120390332617370237171297535300276524473197079138598141527139701) (191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G024082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18230440985867521022754782756832209281208156890214796078415410018857157526016777667699567921940682819683435850105337943403248375558066347600919851958272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38076365505816927509445241945492692098379983234918289769992599743503460445536281969748158783891120390332617370237171297535300276524473197079138598141527139701 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720) * (18230440985867521022754782756832209281208156890214796078415410018857157526016777667699567921940682819683435850105337943403248375558066347600919851958272000000000000000000000 : Int) = (9005133585219094384100150937414612528902534499705852519357000302383767347061383972015325133915280034118317442636987313332799019450656603664956648171983874447074146410694299 : Int) * 191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P07LogY) * q11EdgeS001G024082P07LogP6) / ((1 : Rat) - (q11EdgeS001G024082P07LogY ^ 2))))) + ((q11EdgeS001G024082P07LogK : Rat) * L2.lo)) = N3.frac (9005133585219094384100150937414612528902534499705852519357000302383767347061383972015325133915280034118317442636987313332799019450656603664956648171983874447074146410694299) (18230440985867521022754782756832209281208156890214796078415410018857157526016777667699567921940682819683435850105337943403248375558066347600919851958272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (496519555511610953868990106078651705954600631670490130200532908465796436623391393758071224241996712424217621557404021801091027757121428013038497004857065472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25625354008272998842664948547147615299491772218405375737610421452280403478377319860215386760522398509657577253871762733195386825708008 : Int) * 496519555511610953868990106078651705954600631670490130200532908465796436623391393758071224241996712424217621557404021801091027757121428013038497004857065472 + (91119793605049400883711670067737679698957272178970599529515211424746797596713689705328419659351644927749288473272967659383542946385914762114549 : Int) * 128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785) * (191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720 : Int) = (-38076365505746765268369353906812234112427825221550092670414792381865733732739226935598689242818017507194916603642804345410880091426747869010421443774698936971 : Int) * 128650498728196281505374284796819553711960352341674587204999929535607199807223405031616558027671146959986239876865496749110371762870785 * 496519555511610953868990106078651705954600631670490130200532908465796436623391393758071224241996712424217621557404021801091027757121428013038497004857065472 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P07LogY) * q11EdgeS001G024082P07LogP6) / ((1 : Rat) - (q11EdgeS001G024082P07LogY ^ 2))))) = N3.frac (-38076365505746765268369353906812234112427825221550092670414792381865733732739226935598689242818017507194916603642804345410880091426747869010421443774698936971) (191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900937217078 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-38076365505746765268369353906812234112427825221550092670414792381865733732739226935598689242818017507194916603642804345410880091426747869010421443774698936971 : Int) * 900937217078 + (1 : Int) * 191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720) * (191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720 : Int) = (-38076365505534586189463103939912627507074200906155717585350038703816540230644735777579811023614220401502398009376199268592519115223910097305103598533541550731 : Int) * 191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720 * 900937217078 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P07LogY) * q11EdgeS001G024082P07LogP6) / ((1 : Rat) - (q11EdgeS001G024082P07LogY ^ 2))))) + ((q11EdgeS001G024082P07LogUp - q11EdgeS001G024082P07LogDown) / q11EdgeS001G024082P07LogDown)) = N3.frac (-38076365505534586189463103939912627507074200906155717585350038703816540230644735777579811023614220401502398009376199268592519115223910097305103598533541550731) (191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G024082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (18230440985867521022754782756832209281208156890214796078415410018857157526016777667699567921940682819683435850105337943403248375558066347600919851958272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-38076365505534586189463103939912627507074200906155717585350038703816540230644735777579811023614220401502398009376199268592519115223910097305103598533541550731 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720) * (18230440985867521022754782756832209281208156890214796078415410018857157526016777667699567921940682819683435850105337943403248375558066347600919851958272000000000000000000000 : Int) = (9005133585246020550651101753993671634636915557407235451203149964676253434385407348664006716211356396292072781515060124767173346690662444745379530756982705123631670266558821 : Int) * 191160028871970217239561190840280906792521243193138700127205169759331628100005686596857421333168734283323784299600548393420045686491749785019821346869970206720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P07LogY) * q11EdgeS001G024082P07LogP6) / ((1 : Rat) - (q11EdgeS001G024082P07LogY ^ 2))))) + ((q11EdgeS001G024082P07LogUp - q11EdgeS001G024082P07LogDown) / q11EdgeS001G024082P07LogDown)) + ((q11EdgeS001G024082P07LogK : Rat) * L2.hi)) = N3.frac (9005133585246020550651101753993671634636915557407235451203149964676253434385407348664006716211356396292072781515060124767173346690662444745379530756982705123631670266558821) (18230440985867521022754782756832209281208156890214796078415410018857157526016777667699567921940682819683435850105337943403248375558066347600919851958272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18230440985867521022754782756832209281208156890214796078415410018857157526016777667699567921940682819683435850105337943403248375558066347600919851958272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543116268789 : Int) * 18230440985867521022754782756832209281208156890214796078415410018857157526016777667699567921940682819683435850105337943403248375558066347600919851958272000000000000000000000 ≤ (9005133585219094384100150937414612528902534499705852519357000302383767347061383972015325133915280034118317442636987313332799019450656603664956648171983874447074146410694299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2146581718942353209048320516599730378398145882519002333232723310096940967955514417176673582920663275237990314127683331125747286943479940235981028553098680588236507813249024 rfl
  have hInt115 : (9005133585219094384100150937414612528902534499705852519357000302383767347061383972015325133915280034118317442636987313332799019450656603664956648171983874447074146410694299 : Int) * 1099511627776 < ((543116268789 : Int)+1) * 18230440985867521022754782756832209281208156890214796078415410018857157526016777667699567921940682819683435850105337943403248375558066347600919851958272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16083859266925167813706462240232478902810011007695793745182686708760216558061263250522894339020019544445445535977654612277501088614586407364938823405173319411763492186750975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P07LogY) * q11EdgeS001G024082P07LogP6) / ((1 : Rat) - (q11EdgeS001G024082P07LogY ^ 2))))) + ((q11EdgeS001G024082P07LogK : Rat) * L2.lo))) = N3.frac (543116268789) 1099511627776 := root129_rdn_cert (543116268789 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (18230440985867521022754782756832209281208156890214796078415410018857157526016777667699567921940682819683435850105337943403248375558066347600919851958272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543116268791 : Int)-1) * 18230440985867521022754782756832209281208156890214796078415410018857157526016777667699567921940682819683435850105337943403248375558066347600919851958272000000000000000000000 < (9005133585246020550651101753993671634636915557407235451203149964676253434385407348664006716211356396292072781515060124767173346690662444745379530756982705123631670266558821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13521773947278448163651222900291733738298117312767490240141378978710006250406570984147330212642226852154888958079967331486218665469147750105248172833193099449789095761412095 rfl
  have hInt119 : (9005133585246020550651101753993671634636915557407235451203149964676253434385407348664006716211356396292072781515060124767173346690662444745379530756982705123631670266558821 : Int) * 1099511627776 ≤ (543116268791 : Int) * 18230440985867521022754782756832209281208156890214796078415410018857157526016777667699567921940682819683435850105337943403248375558066347600919851958272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4708667038589072859103559856540475542910039577447305838274031040147151275610206683552237709298455967528546892025370611917029710088918597495671679125078900550210904238587904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P07LogY) * q11EdgeS001G024082P07LogP6) / ((1 : Rat) - (q11EdgeS001G024082P07LogY ^ 2))))) + ((q11EdgeS001G024082P07LogUp - q11EdgeS001G024082P07LogDown) / q11EdgeS001G024082P07LogDown)) + ((q11EdgeS001G024082P07LogK : Rat) * L2.hi))) = N3.frac (543116268791) 1099511627776 := root129_rup_cert (543116268791 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G024082P07LogPositive.lo = N3.frac (543116268789) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G024082P07LogPositive.hi = N3.frac (543116268791) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543116268789 : Int) * 1099511627776 = (543116268789 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P07LogY) * q11EdgeS001G024082P07LogP6) / ((1 : Rat) - (q11EdgeS001G024082P07LogY ^ 2))))) + ((q11EdgeS001G024082P07LogK : Rat) * L2.lo))) = q11EdgeS001G024082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543116268791 : Int) * 1099511627776 = (543116268791 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G024082P07LogY * q11EdgeS001G024082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P07LogY) * q11EdgeS001G024082P07LogP6) / ((1 : Rat) - (q11EdgeS001G024082P07LogY ^ 2))))) + ((q11EdgeS001G024082P07LogUp - q11EdgeS001G024082P07LogDown) / q11EdgeS001G024082P07LogDown)) + ((q11EdgeS001G024082P07LogK : Rat) * L2.hi))) = q11EdgeS001G024082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G024082P07LogValue : QI := ⟨((543116268789 : Rat) / 1099511627776), ((543116268791 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G024082P07LogValue_exact : logI q11EdgeS001G024082P07LogArgument = q11EdgeS001G024082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082P07LogArgument q11EdgeS001G024082P07LogK q11EdgeS001G024082P07LogPositive q11EdgeS001G024082P07LogValue q11EdgeS001G024082P07LogK_exact q11EdgeS001G024082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P07LogArgument = N3.frac (40206046753388675810965248173122969614569) (24533904846114144167702729687273062890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24533904846114144167702729687273062890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24533904846114144167702729687273062890624 rfl
  have hInt7 : (0 : Int) * 24533904846114144167702729687273062890625 < (40206046753388675810965248173122969614569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40206046753388675810965248173122969614568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P07LogPositive.lo = N3.frac (543116268789) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G024082P07LogPositive.hi = N3.frac (543116268791) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G024082P07LogValue.lo = N3.frac (543116268789) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G024082P07LogValue.hi = N3.frac (543116268791) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (543116268789 : Int) * 1099511627776 = (543116268789 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G024082P07LogPositive.lo = q11EdgeS001G024082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (543116268791 : Int) * 1099511627776 = (543116268791 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G024082P07LogPositive.hi = q11EdgeS001G024082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082P07AtanMagnitude : Rat := ((199730315195148238163 : Rat) / 17715754159375000000)
def q11EdgeS001G024082P07AtanReduced : Rat := ((17715754159375000000 : Rat) / 199730315195148238163)
def q11EdgeS001G024082P07AtanRatio : Rat := ((17715754159375000000 : Rat) / 199730315195148238163)
def q11EdgeS001G024082P07AtanDown : Rat := ((48762446687 : Rat) / 549755813888)
def q11EdgeS001G024082P07AtanUp : Rat := ((97524893375 : Rat) / 1099511627776)
def q11EdgeS001G024082P07AtanIndex : Nat := 0
theorem q11EdgeS001G024082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082P07AtanArgument = q11EdgeS001G024082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082P07AtanArgument = N3.frac (199730315195148238163) (17715754159375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17715754159375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17715754159374999999 rfl
  have hInt5 : (0 : Int) * 17715754159375000000 ≤ (199730315195148238163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199730315195148238163 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082P07AtanMagnitude = N3.frac (199730315195148238163) (17715754159375000000) := rfl
  have hInt8 : (17715754159375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17715754159375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199730315195148238163 : Int) * 17715754159375000000 = (199730315195148238163 : Int) * 17715754159375000000 := rfl
  have hBridge11 : q11EdgeS001G024082P07AtanArgument = q11EdgeS001G024082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082P07AtanMagnitude = q11EdgeS001G024082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G024082P07AtanMagnitude = N3.frac (199730315195148238163) (17715754159375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17715754159375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17715754159374999999 rfl
  have hInt5 : (1 : Int) * 17715754159375000000 < (199730315195148238163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182014561035773238162 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17715754159375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199730315195148238163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199730315195148238163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 17715754159375000000 * (199730315195148238163 : Int) = (17715754159375000000 : Int) * 1 * (199730315195148238163 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082P07AtanMagnitude) = N3.frac (17715754159375000000) (199730315195148238163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082P07AtanReduced = N3.frac (17715754159375000000) (199730315195148238163) := rfl
  have hInt14 : (199730315195148238163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199730315195148238163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17715754159375000000 : Int) * 199730315195148238163 = (17715754159375000000 : Int) * 199730315195148238163 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082P07AtanMagnitude) = q11EdgeS001G024082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082P07AtanIndex_exact : atIdx q11EdgeS001G024082P07AtanReduced = q11EdgeS001G024082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G024082P07AtanReduced = N3.frac (17715754159375000000) (199730315195148238163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (199730315195148238163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199730315195148238162 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (17715754159375000000 : Int) * 8 < (1 : Int) * 199730315195148238163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58004281920148238162 rfl
  have hBridge13 : q11EdgeS001G024082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082P07AtanIndex]
theorem q11EdgeS001G024082P07AtanRatio_exact : (q11EdgeS001G024082P07AtanReduced - (q11EdgeS001G024082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082P07AtanReduced * ((q11EdgeS001G024082P07AtanIndex : Rat) / 4)) = q11EdgeS001G024082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G024082P07AtanReduced = N3.frac (17715754159375000000) (199730315195148238163) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199730315195148238163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199730315195148238163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((17715754159375000000 : Int) * 1 - (0 : Int) * 199730315195148238163) * (199730315195148238163 : Int) = (17715754159375000000 : Int) * 199730315195148238163 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082P07AtanReduced - ((q11EdgeS001G024082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (17715754159375000000) (199730315195148238163) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199730315195148238163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17715754159375000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 199730315195148238163 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082P07AtanReduced * ((q11EdgeS001G024082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082P07AtanReduced * ((q11EdgeS001G024082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (199730315195148238163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (199730315195148238163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17715754159375000000 : Int) * 1 * (199730315195148238163 : Int) = (17715754159375000000 : Int) * 199730315195148238163 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P07AtanReduced - ((q11EdgeS001G024082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P07AtanReduced * ((q11EdgeS001G024082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (17715754159375000000) (199730315195148238163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082P07AtanRatio = N3.frac (17715754159375000000) (199730315195148238163) := rfl
  have hInt35 : (199730315195148238163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (199730315195148238163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (17715754159375000000 : Int) * 199730315195148238163 = (17715754159375000000 : Int) * 199730315195148238163 := rfl
  have hBridge38 : ((q11EdgeS001G024082P07AtanReduced - ((q11EdgeS001G024082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P07AtanReduced * ((q11EdgeS001G024082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082P07AtanDown_exact : rdn q11EdgeS001G024082P07AtanRatio = q11EdgeS001G024082P07AtanDown := by
  have hBridge1 : q11EdgeS001G024082P07AtanRatio = N3.frac (17715754159375000000) (199730315195148238163) := rfl
  have hInt2 : 0 < (199730315195148238163 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97524893374 : Int) * 199730315195148238163 ≤ (17715754159375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91604851829467368038 rfl
  have hInt4 : (17715754159375000000 : Int) * 1099511627776 < ((97524893374 : Int)+1) * 199730315195148238163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108125463365680870124 rfl
  have hBridge5 : (rdn q11EdgeS001G024082P07AtanRatio) = N3.frac (97524893374) 1099511627776 := root129_rdn_cert (97524893374 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97524893374 : Int) * 549755813888 = (48762446687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082P07AtanRatio) = q11EdgeS001G024082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082P07AtanUp_exact : rup q11EdgeS001G024082P07AtanRatio = q11EdgeS001G024082P07AtanUp := by
  have hBridge1 : q11EdgeS001G024082P07AtanRatio = N3.frac (17715754159375000000) (199730315195148238163) := rfl
  have hInt2 : 0 < (199730315195148238163 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97524893375 : Int)-1) * 199730315195148238163 < (17715754159375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91604851829467368037 rfl
  have hInt4 : (17715754159375000000 : Int) * 1099511627776 ≤ (97524893375 : Int) * 199730315195148238163 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108125463365680870125 rfl
  have hBridge5 : (rup q11EdgeS001G024082P07AtanRatio) = N3.frac (97524893375) 1099511627776 := root129_rup_cert (97524893375 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P07AtanUp = N3.frac (97524893375) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97524893375 : Int) * 1099511627776 = (97524893375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082P07AtanRatio) = q11EdgeS001G024082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082P07AtanH0 : Rat := ((8714981892269790759128580931794069669224429094968366793334658493789523931999495644385492655220099876020171803271867771397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G024082P07AtanH1 : Rat := ((9591736083674244431550072242859044788171953948552692868835597052806210637439356616216400242874427 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G024082P07AtanH2 : Rat := ((19024782868854609543052907623893072284556235355154998726225346677255042437 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G024082P07AtanH3 : Rat := ((8988062386916985391672045147859988806109687436735 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G024082P07AtanH4 : Rat := ((3303146018078107574958263 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G024082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P07AtanP1 : Rat := ((2377776206902517275969 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G024082P07AtanP2 : Rat := ((5653819690111722645420585020650504104888961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G024082P07AtanP3 : Rat := ((13443517937264617533491969571921824167666158314993003736938678209 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G024082P07AtanP4 : Rat := ((31965677088295015485008065791645527200379865568842869272796457110405828374382139659521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G024082P07AtanP5 : Rat := ((76007226418076824738886421427627441059658493238002960604850419813696724138603120942326271346282614055350849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G024082P07AtanP6 : Rat := ((180728174529555517084958004810209883157668261890892420818346134816765845055879978999474643005560549021766138885758694428051447681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G024082P07AtanH6_exact : hsum (-q11EdgeS001G024082P07AtanDown ^ 2) 6 0 = q11EdgeS001G024082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48762446687 : Int) * (48762446687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07AtanDown ^ 2) = (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) := pow_two q11EdgeS001G024082P07AtanDown
  have hBridge8 : (q11EdgeS001G024082P07AtanDown ^ 2) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P07AtanDown ^ 2)) = N3.frac (-2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082P07AtanH5_exact : hsum (-q11EdgeS001G024082P07AtanDown ^ 2) 5 1 = q11EdgeS001G024082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48762446687 : Int) * (48762446687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07AtanDown ^ 2) = (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) := pow_two q11EdgeS001G024082P07AtanDown
  have hBridge8 : (q11EdgeS001G024082P07AtanDown ^ 2) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P07AtanDown ^ 2)) = N3.frac (-2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2377776206902517275969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH6)) = q11EdgeS001G024082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P07AtanDown ^ 2) 5 0 q11EdgeS001G024082P07AtanH6 q11EdgeS001G024082P07AtanH5 q11EdgeS001G024082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ec1ef1e099b129e3 : q11EdgeS001G024082P07AtanH4 = N3.frac (3303146018078107574958263) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanH4_exact : hsum (-q11EdgeS001G024082P07AtanDown ^ 2) 4 2 = q11EdgeS001G024082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48762446687 : Int) * (48762446687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07AtanDown ^ 2) = (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) := pow_two q11EdgeS001G024082P07AtanDown
  have hBridge8 : (q11EdgeS001G024082P07AtanDown ^ 2) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P07AtanDown ^ 2)) = N3.frac (-2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P07AtanH4 = N3.frac (3303146018078107574958263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ec1ef1e099b129e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2377776206902517275969 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2377776206902517275969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH5) = N3.frac (-2377776206902517275969) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2377776206902517275969 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303146018078107574958263 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH5)) = N3.frac (3303146018078107574958263) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303146018078107574958263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303146018078107574958263 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH5)) = q11EdgeS001G024082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P07AtanDown ^ 2) 4 1 q11EdgeS001G024082P07AtanH5 q11EdgeS001G024082P07AtanH4 q11EdgeS001G024082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2c35281008400905 : q11EdgeS001G024082P07AtanH3 = N3.frac (8988062386916985391672045147859988806109687436735) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanH3_exact : hsum (-q11EdgeS001G024082P07AtanDown ^ 2) 3 3 = q11EdgeS001G024082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48762446687 : Int) * (48762446687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07AtanDown ^ 2) = (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) := pow_two q11EdgeS001G024082P07AtanDown
  have hBridge8 : (q11EdgeS001G024082P07AtanDown ^ 2) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P07AtanDown ^ 2)) = N3.frac (-2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P07AtanH3 = N3.frac (8988062386916985391672045147859988806109687436735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2c35281008400905
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P07AtanH4 = N3.frac (3303146018078107574958263) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ec1ef1e099b129e3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2377776206902517275969 : Int) * (3303146018078107574958263 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7854142009710916387607822081716054001627881847 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH4) = N3.frac (-7854142009710916387607822081716054001627881847) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7854142009710916387607822081716054001627881847 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8988062386916985391672045147859988806109687436735 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH4)) = N3.frac (8988062386916985391672045147859988806109687436735) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8988062386916985391672045147859988806109687436735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8988062386916985391672045147859988806109687436735 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH4)) = q11EdgeS001G024082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P07AtanDown ^ 2) 3 2 q11EdgeS001G024082P07AtanH4 q11EdgeS001G024082P07AtanH3 q11EdgeS001G024082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_77142b03d4b634e2 : q11EdgeS001G024082P07AtanH2 = N3.frac (19024782868854609543052907623893072284556235355154998726225346677255042437) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanH2_exact : hsum (-q11EdgeS001G024082P07AtanDown ^ 2) 2 4 = q11EdgeS001G024082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48762446687 : Int) * (48762446687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07AtanDown ^ 2) = (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) := pow_two q11EdgeS001G024082P07AtanDown
  have hBridge8 : (q11EdgeS001G024082P07AtanDown ^ 2) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P07AtanDown ^ 2)) = N3.frac (-2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P07AtanH2 = N3.frac (19024782868854609543052907623893072284556235355154998726225346677255042437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_77142b03d4b634e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P07AtanH3 = N3.frac (8988062386916985391672045147859988806109687436735) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2c35281008400905
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2377776206902517275969 : Int) * (8988062386916985391672045147859988806109687436735 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-21371600889766655143247125267768453927647743140262560937034094223321215 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH3) = N3.frac (-21371600889766655143247125267768453927647743140262560937034094223321215) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-21371600889766655143247125267768453927647743140262560937034094223321215 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19024782868854609543052907623893072284556235355154998726225346677255042437 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH3)) = N3.frac (19024782868854609543052907623893072284556235355154998726225346677255042437) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19024782868854609543052907623893072284556235355154998726225346677255042437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19024782868854609543052907623893072284556235355154998726225346677255042437 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH3)) = q11EdgeS001G024082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P07AtanDown ^ 2) 2 3 q11EdgeS001G024082P07AtanH3 q11EdgeS001G024082P07AtanH2 q11EdgeS001G024082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c5b1f4ba43918e09 : q11EdgeS001G024082P07AtanH1 = N3.frac (9591736083674244431550072242859044788171953948552692868835597052806210637439356616216400242874427) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanH1_exact : hsum (-q11EdgeS001G024082P07AtanDown ^ 2) 1 5 = q11EdgeS001G024082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48762446687 : Int) * (48762446687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07AtanDown ^ 2) = (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) := pow_two q11EdgeS001G024082P07AtanDown
  have hBridge8 : (q11EdgeS001G024082P07AtanDown ^ 2) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P07AtanDown ^ 2)) = N3.frac (-2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P07AtanH1 = N3.frac (9591736083674244431550072242859044788171953948552692868835597052806210637439356616216400242874427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c5b1f4ba43918e09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P07AtanH2 = N3.frac (19024782868854609543052907623893072284556235355154998726225346677255042437) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_77142b03d4b634e2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2377776206902517275969 : Int) * (19024782868854609543052907623893072284556235355154998726225346677255042437 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-45236676047049104255592095523114166383216845673611620573907076235444765985017740332510735296453 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH2) = N3.frac (-45236676047049104255592095523114166383216845673611620573907076235444765985017740332510735296453) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-45236676047049104255592095523114166383216845673611620573907076235444765985017740332510735296453 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9591736083674244431550072242859044788171953948552692868835597052806210637439356616216400242874427 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH2)) = N3.frac (9591736083674244431550072242859044788171953948552692868835597052806210637439356616216400242874427) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9591736083674244431550072242859044788171953948552692868835597052806210637439356616216400242874427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9591736083674244431550072242859044788171953948552692868835597052806210637439356616216400242874427 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH2)) = q11EdgeS001G024082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P07AtanDown ^ 2) 1 4 q11EdgeS001G024082P07AtanH2 q11EdgeS001G024082P07AtanH1 q11EdgeS001G024082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_428e73e8a5a02a1e : q11EdgeS001G024082P07AtanH0 = N3.frac (8714981892269790759128580931794069669224429094968366793334658493789523931999495644385492655220099876020171803271867771397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanH0_exact : hsum (-q11EdgeS001G024082P07AtanDown ^ 2) 0 6 = q11EdgeS001G024082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48762446687 : Int) * (48762446687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P07AtanDown ^ 2) = (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) := pow_two q11EdgeS001G024082P07AtanDown
  have hBridge8 : (q11EdgeS001G024082P07AtanDown ^ 2) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P07AtanDown ^ 2)) = N3.frac (-2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P07AtanH0 = N3.frac (8714981892269790759128580931794069669224429094968366793334658493789523931999495644385492655220099876020171803271867771397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_428e73e8a5a02a1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P07AtanH1 = N3.frac (9591736083674244431550072242859044788171953948552692868835597052806210637439356616216400242874427) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c5b1f4ba43918e09
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2377776206902517275969 : Int) * (9591736083674244431550072242859044788171953948552692868835597052806210637439356616216400242874427 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-22807001842648950986419000813778128190053885650050659749555051536007328047725780801735029463179016485106019858571744763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH1) = N3.frac (-22807001842648950986419000813778128190053885650050659749555051536007328047725780801735029463179016485106019858571744763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-22807001842648950986419000813778128190053885650050659749555051536007328047725780801735029463179016485106019858571744763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8714981892269790759128580931794069669224429094968366793334658493789523931999495644385492655220099876020171803271867771397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH1)) = N3.frac (8714981892269790759128580931794069669224429094968366793334658493789523931999495644385492655220099876020171803271867771397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8714981892269790759128580931794069669224429094968366793334658493789523931999495644385492655220099876020171803271867771397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8714981892269790759128580931794069669224429094968366793334658493789523931999495644385492655220099876020171803271867771397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P07AtanDown ^ 2)) * q11EdgeS001G024082P07AtanH1)) = q11EdgeS001G024082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P07AtanDown ^ 2) 0 5 q11EdgeS001G024082P07AtanH1 q11EdgeS001G024082P07AtanH0 q11EdgeS001G024082P07AtanH1_exact hBridge33
theorem q11EdgeS001G024082P07AtanP0_exact : (q11EdgeS001G024082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G024082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_45aad7569cf2321f : q11EdgeS001G024082P07AtanP1 = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanP1_exact : (q11EdgeS001G024082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G024082P07AtanP1 = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_45aad7569cf2321f
  have hBridge2 : q11EdgeS001G024082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48762446687 : Int) * (48762446687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P07AtanDown ^ 2) = (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) := pow_two q11EdgeS001G024082P07AtanDown
  have hBridge10 : (q11EdgeS001G024082P07AtanDown ^ 2) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2377776206902517275969 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P07AtanP0 * (q11EdgeS001G024082P07AtanDown ^ 2)) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2377776206902517275969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2377776206902517275969 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P07AtanP0 * (q11EdgeS001G024082P07AtanDown ^ 2)) = q11EdgeS001G024082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P07AtanDown ^ 2) 0 q11EdgeS001G024082P07AtanP0 q11EdgeS001G024082P07AtanP1 q11EdgeS001G024082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_24cd67ecda1df20e : q11EdgeS001G024082P07AtanP2 = N3.frac (5653819690111722645420585020650504104888961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanP2_exact : (q11EdgeS001G024082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G024082P07AtanP2 = N3.frac (5653819690111722645420585020650504104888961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_24cd67ecda1df20e
  have hBridge2 : q11EdgeS001G024082P07AtanP1 = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_45aad7569cf2321f
  have hBridge3 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48762446687 : Int) * (48762446687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P07AtanDown ^ 2) = (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) := pow_two q11EdgeS001G024082P07AtanDown
  have hBridge10 : (q11EdgeS001G024082P07AtanDown ^ 2) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2377776206902517275969 : Int) * (2377776206902517275969 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5653819690111722645420585020650504104888961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P07AtanP1 * (q11EdgeS001G024082P07AtanDown ^ 2)) = N3.frac (5653819690111722645420585020650504104888961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5653819690111722645420585020650504104888961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5653819690111722645420585020650504104888961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P07AtanP1 * (q11EdgeS001G024082P07AtanDown ^ 2)) = q11EdgeS001G024082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P07AtanDown ^ 2) 1 q11EdgeS001G024082P07AtanP1 q11EdgeS001G024082P07AtanP2 q11EdgeS001G024082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_83cae7e339efbe4a : q11EdgeS001G024082P07AtanP3 = N3.frac (13443517937264617533491969571921824167666158314993003736938678209) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanP3_exact : (q11EdgeS001G024082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G024082P07AtanP3 = N3.frac (13443517937264617533491969571921824167666158314993003736938678209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_83cae7e339efbe4a
  have hBridge2 : q11EdgeS001G024082P07AtanP2 = N3.frac (5653819690111722645420585020650504104888961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_24cd67ecda1df20e
  have hBridge3 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48762446687 : Int) * (48762446687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P07AtanDown ^ 2) = (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) := pow_two q11EdgeS001G024082P07AtanDown
  have hBridge10 : (q11EdgeS001G024082P07AtanDown ^ 2) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5653819690111722645420585020650504104888961 : Int) * (2377776206902517275969 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (13443517937264617533491969571921824167666158314993003736938678209 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P07AtanP2 * (q11EdgeS001G024082P07AtanDown ^ 2)) = N3.frac (13443517937264617533491969571921824167666158314993003736938678209) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13443517937264617533491969571921824167666158314993003736938678209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (13443517937264617533491969571921824167666158314993003736938678209 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P07AtanP2 * (q11EdgeS001G024082P07AtanDown ^ 2)) = q11EdgeS001G024082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P07AtanDown ^ 2) 2 q11EdgeS001G024082P07AtanP2 q11EdgeS001G024082P07AtanP3 q11EdgeS001G024082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_49ceec4299665207 : q11EdgeS001G024082P07AtanP4 = N3.frac (31965677088295015485008065791645527200379865568842869272796457110405828374382139659521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanP4_exact : (q11EdgeS001G024082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G024082P07AtanP4 = N3.frac (31965677088295015485008065791645527200379865568842869272796457110405828374382139659521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_49ceec4299665207
  have hBridge2 : q11EdgeS001G024082P07AtanP3 = N3.frac (13443517937264617533491969571921824167666158314993003736938678209) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_83cae7e339efbe4a
  have hBridge3 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48762446687 : Int) * (48762446687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P07AtanDown ^ 2) = (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) := pow_two q11EdgeS001G024082P07AtanDown
  have hBridge10 : (q11EdgeS001G024082P07AtanDown ^ 2) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13443517937264617533491969571921824167666158314993003736938678209 : Int) * (2377776206902517275969 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (31965677088295015485008065791645527200379865568842869272796457110405828374382139659521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P07AtanP3 * (q11EdgeS001G024082P07AtanDown ^ 2)) = N3.frac (31965677088295015485008065791645527200379865568842869272796457110405828374382139659521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31965677088295015485008065791645527200379865568842869272796457110405828374382139659521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (31965677088295015485008065791645527200379865568842869272796457110405828374382139659521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P07AtanP3 * (q11EdgeS001G024082P07AtanDown ^ 2)) = q11EdgeS001G024082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P07AtanDown ^ 2) 3 q11EdgeS001G024082P07AtanP3 q11EdgeS001G024082P07AtanP4 q11EdgeS001G024082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6606211ff119f67b : q11EdgeS001G024082P07AtanP5 = N3.frac (76007226418076824738886421427627441059658493238002960604850419813696724138603120942326271346282614055350849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanP5_exact : (q11EdgeS001G024082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G024082P07AtanP5 = N3.frac (76007226418076824738886421427627441059658493238002960604850419813696724138603120942326271346282614055350849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6606211ff119f67b
  have hBridge2 : q11EdgeS001G024082P07AtanP4 = N3.frac (31965677088295015485008065791645527200379865568842869272796457110405828374382139659521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_49ceec4299665207
  have hBridge3 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48762446687 : Int) * (48762446687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P07AtanDown ^ 2) = (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) := pow_two q11EdgeS001G024082P07AtanDown
  have hBridge10 : (q11EdgeS001G024082P07AtanDown ^ 2) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31965677088295015485008065791645527200379865568842869272796457110405828374382139659521 : Int) * (2377776206902517275969 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (76007226418076824738886421427627441059658493238002960604850419813696724138603120942326271346282614055350849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P07AtanP4 * (q11EdgeS001G024082P07AtanDown ^ 2)) = N3.frac (76007226418076824738886421427627441059658493238002960604850419813696724138603120942326271346282614055350849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76007226418076824738886421427627441059658493238002960604850419813696724138603120942326271346282614055350849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (76007226418076824738886421427627441059658493238002960604850419813696724138603120942326271346282614055350849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P07AtanP4 * (q11EdgeS001G024082P07AtanDown ^ 2)) = q11EdgeS001G024082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P07AtanDown ^ 2) 4 q11EdgeS001G024082P07AtanP4 q11EdgeS001G024082P07AtanP5 q11EdgeS001G024082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1d4928195b0b6db9 : q11EdgeS001G024082P07AtanP6 = N3.frac (180728174529555517084958004810209883157668261890892420818346134816765845055879978999474643005560549021766138885758694428051447681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanP6_exact : (q11EdgeS001G024082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G024082P07AtanP6 = N3.frac (180728174529555517084958004810209883157668261890892420818346134816765845055879978999474643005560549021766138885758694428051447681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1d4928195b0b6db9
  have hBridge2 : q11EdgeS001G024082P07AtanP5 = N3.frac (76007226418076824738886421427627441059658493238002960604850419813696724138603120942326271346282614055350849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6606211ff119f67b
  have hBridge3 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48762446687 : Int) * (48762446687 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2377776206902517275969 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P07AtanDown ^ 2) = (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanDown) := pow_two q11EdgeS001G024082P07AtanDown
  have hBridge10 : (q11EdgeS001G024082P07AtanDown ^ 2) = N3.frac (2377776206902517275969) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76007226418076824738886421427627441059658493238002960604850419813696724138603120942326271346282614055350849 : Int) * (2377776206902517275969 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (180728174529555517084958004810209883157668261890892420818346134816765845055879978999474643005560549021766138885758694428051447681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P07AtanP5 * (q11EdgeS001G024082P07AtanDown ^ 2)) = N3.frac (180728174529555517084958004810209883157668261890892420818346134816765845055879978999474643005560549021766138885758694428051447681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180728174529555517084958004810209883157668261890892420818346134816765845055879978999474643005560549021766138885758694428051447681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (180728174529555517084958004810209883157668261890892420818346134816765845055879978999474643005560549021766138885758694428051447681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P07AtanP5 * (q11EdgeS001G024082P07AtanDown ^ 2)) = q11EdgeS001G024082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P07AtanDown ^ 2) 5 q11EdgeS001G024082P07AtanP5 q11EdgeS001G024082P07AtanP6 q11EdgeS001G024082P07AtanP5_exact hBridge19
def q11EdgeS001G024082P07AtanSeries : QI := ⟨((1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353 : Rat) / (45045 * 2 ^ 507)), ((1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G024082P07AtanShifted : QI := ⟨((1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353 : Rat) / (45045 * 2 ^ 507)), ((1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G024082P07AtanPositive : QI := ⟨((533616460751053803757944061134571024963379419182358412409786465444625065473416272576265116031576483311323540914576561525321630726806764664524104005561113961804593987601221 : Rat) / (859165191650390625 * 2 ^ 507)), ((533616460751382373125611126610389934064506306824010005468314277397114002285203654624033849065560860061619385740709958446519989302906740775219024156147935180090265173212347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G024082P07AtanValue : QI := ⟨((814919244049 : Rat) / 549755813888), ((407459622025 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_56f4441be5ee40ac : q11EdgeS001G024082P07AtanSeries.lo = N3.frac (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca962aa44b895ab2 : q11EdgeS001G024082P07AtanSeries.hi = N3.frac (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanSeries_exact : atser q11EdgeS001G024082P07AtanRatio = q11EdgeS001G024082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082P07AtanRatio q11EdgeS001G024082P07AtanDown q11EdgeS001G024082P07AtanUp q11EdgeS001G024082P07AtanH0 q11EdgeS001G024082P07AtanP6 q11EdgeS001G024082P07AtanSeries
    q11EdgeS001G024082P07AtanDown_exact q11EdgeS001G024082P07AtanUp_exact q11EdgeS001G024082P07AtanH0_exact q11EdgeS001G024082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P07AtanDown = N3.frac (48762446687) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G024082P07AtanUp = N3.frac (97524893375) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082P07AtanH0 = N3.frac (8714981892269790759128580931794069669224429094968366793334658493789523931999495644385492655220099876020171803271867771397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_428e73e8a5a02a1e
  have hBridge7 : q11EdgeS001G024082P07AtanP6 = N3.frac (180728174529555517084958004810209883157668261890892420818346134816765845055879978999474643005560549021766138885758694428051447681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1d4928195b0b6db9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (48762446687 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48762446687 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (48762446687 : Int) * (8714981892269790759128580931794069669224429094968366793334658493789523931999495644385492655220099876020171803271867771397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (424963839899976049312652686264573105508319948381406645711442431752763381333236019670236296476400192455248937293625104369659716011739 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanH0) = N3.frac (424963839899976049312652686264573105508319948381406645711442431752763381333236019670236296476400192455248937293625104369659716011739) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48762446687 : Int) * (180728174529555517084958004810209883157668261890892420818346134816765845055879978999474643005560549021766138885758694428051447681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8812747975336282207661982359191748980756297835686595481006972310515059033299850011832561880567003716224321349998645920594582674837932282847 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanP6) = N3.frac (8812747975336282207661982359191748980756297835686595481006972310515059033299850011832561880567003716224321349998645920594582674837932282847) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8812747975336282207661982359191748980756297835686595481006972310515059033299850011832561880567003716224321349998645920594582674837932282847 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8812747975336282207661982359191748980756297835686595481006972310515059033299850011832561880567003716224321349998645920594582674837932282847 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanP6) / (13 : Rat)) = N3.frac (8812747975336282207661982359191748980756297835686595481006972310515059033299850011832561880567003716224321349998645920594582674837932282847) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((424963839899976049312652686264573105508319948381406645711442431752763381333236019670236296476400192455248937293625104369659716011739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8812747975336282207661982359191748980756297835686595481006972310515059033299850011832561880567003716224321349998645920594582674837932282847 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanH0) - ((q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanP6) / (13 : Rat))) = N3.frac (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((424963839899976049312652686264573105508319948381406645711442431752763381333236019670236296476400192455248937293625104369659716011739 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8812747975336282207661982359191748980756297835686595481006972310515059033299850011832561880567003716224321349998645920594582674837932282847 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1669686714987420978675196212429513642068471184570550350982630229666789038867100527338140337117751671365967032328116151756813153279826475598336803771008415063 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanH0) + ((q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanP6) / (13 : Rat))) = N3.frac (1669686714987420978675196212429513642068471184570550350982630229666789038867100527338140337117751671365967032328116151756813153279826475598336803771008415063) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((97524893375 : Int) * 549755813888 - (48762446687 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G024082P07AtanUp - q11EdgeS001G024082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1669686714987420978675196212429513642068471184570550350982630229666789038867100527338140337117751671365967032328116151756813153279826475598336803771008415063 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanH0) + ((q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P07AtanUp - q11EdgeS001G024082P07AtanDown)) = N3.frac (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082P07AtanSeries.lo = N3.frac (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56f4441be5ee40ac
  have hBridge52 : q11EdgeS001G024082P07AtanSeries.hi = N3.frac (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca962aa44b895ab2
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanH0) - ((q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanP6) / (13 : Rat))) = q11EdgeS001G024082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanH0) + ((q11EdgeS001G024082P07AtanDown * q11EdgeS001G024082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P07AtanUp - q11EdgeS001G024082P07AtanDown)) = q11EdgeS001G024082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3fa284fe5d672107 : q11EdgeS001G024082P07AtanShifted.lo = N3.frac (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8da8045892e9c2a2 : q11EdgeS001G024082P07AtanShifted.hi = N3.frac (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanShifted_exact : atanS q11EdgeS001G024082P07AtanReduced = q11EdgeS001G024082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082P07AtanReduced q11EdgeS001G024082P07AtanRatio q11EdgeS001G024082P07AtanIndex q11EdgeS001G024082P07AtanSeries q11EdgeS001G024082P07AtanShifted
    q11EdgeS001G024082P07AtanIndex_exact q11EdgeS001G024082P07AtanRatio_exact q11EdgeS001G024082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P07AtanSeries.lo = N3.frac (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56f4441be5ee40ac
  have hBridge5 : q11EdgeS001G024082P07AtanSeries.hi = N3.frac (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ca962aa44b895ab2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082P07AtanSeries.lo) = N3.frac (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082P07AtanSeries.hi) = N3.frac (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082P07AtanShifted.lo = N3.frac (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fa284fe5d672107
  have hBridge17 : q11EdgeS001G024082P07AtanShifted.hi = N3.frac (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8da8045892e9c2a2
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082P07AtanSeries.lo) = q11EdgeS001G024082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082P07AtanSeries.hi) = q11EdgeS001G024082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b64beb4c006f9bb7 : q11EdgeS001G024082P07AtanPositive.lo = N3.frac (533616460751053803757944061134571024963379419182358412409786465444625065473416272576265116031576483311323540914576561525321630726806764664524104005561113961804593987601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_df84f464c13945e8 : q11EdgeS001G024082P07AtanPositive.hi = N3.frac (533616460751382373125611126610389934064506306824010005468314277397114002285203654624033849065560860061619385740709958446519989302906740775219024156147935180090265173212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P07AtanPositive_exact : atanP q11EdgeS001G024082P07AtanMagnitude = q11EdgeS001G024082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082P07AtanMagnitude q11EdgeS001G024082P07AtanReduced q11EdgeS001G024082P07AtanShifted q11EdgeS001G024082P07AtanPositive
    q11EdgeS001G024082P07AtanReduced_exact q11EdgeS001G024082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P07AtanMagnitude = N3.frac (199730315195148238163) (17715754159375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17715754159375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17715754159374999999 rfl
  have hInt7 : (1 : Int) * 17715754159375000000 < (199730315195148238163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182014561035773238162 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082P07AtanShifted.lo = N3.frac (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3fa284fe5d672107
  have hBridge24 : q11EdgeS001G024082P07AtanShifted.hi = N3.frac (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8da8045892e9c2a2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1669686715004586403900902251255512671269647109404833261546148738637791324663771043692527097659538681670226675375100331946310682738850578877691484045864596823 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (533616460751053803757944061134571024963379419182358412409786465444625065473416272576265116031576483311323540914576561525321630726806764664524104005561113961804593987601221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P07AtanShifted.hi) = N3.frac (533616460751053803757944061134571024963379419182358412409786465444625065473416272576265116031576483311323540914576561525321630726806764664524104005561113961804593987601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1669686714987359906331727131993814544530721985750113709838628921560105660548988657979039569157169671712134702992362717209857662663596755140400176900288285353 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (533616460751382373125611126610389934064506306824010005468314277397114002285203654624033849065560860061619385740709958446519989302906740775219024156147935180090265173212347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P07AtanShifted.lo) = N3.frac (533616460751382373125611126610389934064506306824010005468314277397114002285203654624033849065560860061619385740709958446519989302906740775219024156147935180090265173212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082P07AtanPositive.lo = N3.frac (533616460751053803757944061134571024963379419182358412409786465444625065473416272576265116031576483311323540914576561525321630726806764664524104005561113961804593987601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b64beb4c006f9bb7
  have hBridge46 : q11EdgeS001G024082P07AtanPositive.hi = N3.frac (533616460751382373125611126610389934064506306824010005468314277397114002285203654624033849065560860061619385740709958446519989302906740775219024156147935180090265173212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df84f464c13945e8
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (533616460751053803757944061134571024963379419182358412409786465444625065473416272576265116031576483311323540914576561525321630726806764664524104005561113961804593987601221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (533616460751053803757944061134571024963379419182358412409786465444625065473416272576265116031576483311323540914576561525321630726806764664524104005561113961804593987601221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P07AtanShifted.hi) = q11EdgeS001G024082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (533616460751382373125611126610389934064506306824010005468314277397114002285203654624033849065560860061619385740709958446519989302906740775219024156147935180090265173212347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (533616460751382373125611126610389934064506306824010005468314277397114002285203654624033849065560860061619385740709958446519989302906740775219024156147935180090265173212347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P07AtanShifted.lo) = q11EdgeS001G024082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082P07AtanValue_exact : atanI q11EdgeS001G024082P07AtanArgument = q11EdgeS001G024082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082P07AtanArgument q11EdgeS001G024082P07AtanMagnitude q11EdgeS001G024082P07AtanPositive q11EdgeS001G024082P07AtanValue
    q11EdgeS001G024082P07AtanMagnitude_exact q11EdgeS001G024082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P07AtanArgument = N3.frac (199730315195148238163) (17715754159375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17715754159375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17715754159374999999 rfl
  have hInt7 : (0 : Int) * 17715754159375000000 ≤ (199730315195148238163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199730315195148238163 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P07AtanPositive.lo = N3.frac (533616460751053803757944061134571024963379419182358412409786465444625065473416272576265116031576483311323540914576561525321630726806764664524104005561113961804593987601221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b64beb4c006f9bb7
  have hBridge10 : q11EdgeS001G024082P07AtanPositive.hi = N3.frac (533616460751382373125611126610389934064506306824010005468314277397114002285203654624033849065560860061619385740709958446519989302906740775219024156147935180090265173212347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df84f464c13945e8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1629838488098 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (533616460751053803757944061134571024963379419182358412409786465444625065473416272576265116031576483311323540914576561525321630726806764664524104005561113961804593987601221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17803598044918075922848687859469995665216000755707317176706067982115149392312584712665910190862622051429559235455361974967561808646871015024790353439825742201263275114496 rfl
  have hInt13 : (533616460751053803757944061134571024963379419182358412409786465444625065473416272576265116031576483311323540914576561525321630726806764664524104005561113961804593987601221 : Int) * 1099511627776 < ((1629838488098 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 342181460384480631437366473013574935515444743785332364078847788648476517744036451724631212145124567301260115292195867025545600596405393462727122550035374257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G024082P07AtanPositive.lo) = N3.frac (1629838488098) 1099511627776 := root129_rdn_cert (1629838488098 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1629838488100 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (533616460751382373125611126610389934064506306824010005468314277397114002285203654624033849065560860061619385740709958446519989302906740775219024156147935180090265173212347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19084379896465553505454239367030291277556117060124593969891899911475661615763395268713995525508867049778837650918171561468702588479823843331716780738367210190240871350271 rfl
  have hInt17 : (533616460751382373125611126610389934064506306824010005468314277397114002285203654624033849065560860061619385740709958446519989302906740775219024156147935180090265173212347 : Int) * 1099511627776 ≤ (1629838488100 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 340900678532933153854760921506014639903104627480915087285661956719116005520585641168583126810478322302910836876733057439044459816572440634420196122736832789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G024082P07AtanPositive.hi) = N3.frac (1629838488100) 1099511627776 := root129_rup_cert (1629838488100 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082P07AtanValue.lo = N3.frac (814919244049) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G024082P07AtanValue.hi = N3.frac (407459622025) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1629838488098 : Int) * 549755813888 = (814919244049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082P07AtanPositive.lo) = q11EdgeS001G024082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1629838488100 : Int) * 274877906944 = (407459622025 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082P07AtanPositive.hi) = q11EdgeS001G024082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082P07 : EV := ⟨⟨((-871422826189 : Rat) / 1099511627776), ((-871422826187 : Rat) / 1099511627776)⟩, ⟨((543116268789 : Rat) / 2199023255552), ((543116268791 : Rat) / 2199023255552)⟩, ⟨((814919244049 : Rat) / 549755813888), ((407459622025 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G024082P07AtU_exact : edge q11EdgeS001G024082P07U q11EdgeS001G024082Y = q11EdgeS001G024082P07 := by
  refine q11Edge082_exact q11EdgeS001G024082P07U q11EdgeS001G024082Y q11EdgeS001G024082P07LogArgument q11EdgeS001G024082P07AtanArgument q11EdgeS001G024082P07LogValue q11EdgeS001G024082P07AtanValue q11EdgeS001G024082P07
    q11EdgeS001G024082P07LogArgument_exact q11EdgeS001G024082P07AtanArgument_exact q11EdgeS001G024082P07LogValue_exact q11EdgeS001G024082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P07U = N3.frac (199730315195148238163) (156633026038936450625) := rfl
  have hBridge5 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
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
  have hInt17 : 0 < (156633026038936450625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156633026038936450624 rfl
  have hInt18 : (0 : Int) * 156633026038936450625 ≤ (199730315195148238163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199730315195148238163 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082P07LogValue.lo = N3.frac (543116268789) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G024082P07LogValue.hi = N3.frac (543116268791) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (543116268789 : Int) * (2199023255552 : Int) = (543116268789 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.lo) = N3.frac (543116268789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (543116268791 : Int) * (2199023255552 : Int) = (543116268791 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.hi) = N3.frac (543116268791) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082P07AtanValue.lo = N3.frac (814919244049) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G024082P07AtanValue.hi = N3.frac (407459622025) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((543116268789 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655906986763 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1655906986763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156633026038936450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344439666847103220765027205120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199730315195148238163 : Int) * (-1655906986763 : Int) * (344439666847103220765027205120000 : Int) = (-330734824400022151373601612436369 : Int) * 156633026038936450625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.lo) - (1 : Rat))) = N3.frac (-330734824400022151373601612436369) (344439666847103220765027205120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (814919244049 : Int) * (2152747917794395129781420032 : Int) = (360922724682895061657734375 : Int) * 250612841662298321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082P07AtanValue.lo) = N3.frac (360922724682895061657734375) (2152747917794395129781420032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344439666847103220765027205120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11877229891279421405690593280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-330734824400022151373601612436369 : Int) * 2152747917794395129781420032 + (360922724682895061657734375 : Int) * 344439666847103220765027205120000) * (11877229891279421405690593280000 : Int) = (-9413351325888239362357383187461 : Int) * 344439666847103220765027205120000 * 2152747917794395129781420032 := rfl
  have hBridge57 : ((q11EdgeS001G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P07AtanValue.lo)) = N3.frac (-9413351325888239362357383187461) (11877229891279421405690593280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((543116268791 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655906986761 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1655906986761) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156633026038936450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344439666847103220765027205120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199730315195148238163 : Int) * (-1655906986761 : Int) * (344439666847103220765027205120000 : Int) = (-330734824399622690743211315960043 : Int) * 156633026038936450625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.hi) - (1 : Rat))) = N3.frac (-330734824399622690743211315960043) (344439666847103220765027205120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076373958897197564890710016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (407459622025 : Int) * (1076373958897197564890710016 : Int) = (180461362341668977755859375 : Int) * 250612841662298321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082P07AtanValue.hi) = N3.frac (180461362341668977755859375) (1076373958897197564890710016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344439666847103220765027205120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076373958897197564890710016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344439666847103220765027205120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-330734824399622690743211315960043 : Int) * 1076373958897197564890710016 + (180461362341668977755859375 : Int) * 344439666847103220765027205120000) * (344439666847103220765027205120000 : Int) = (-272987188450288617861336315960043 : Int) * 344439666847103220765027205120000 * 1076373958897197564890710016 := rfl
  have hBridge77 : ((q11EdgeS001G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P07AtanValue.hi)) = N3.frac (-272987188450288617861336315960043) (344439666847103220765027205120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11877229891279421405690593280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-871422826189 : Int) * 11877229891279421405690593280000 ≤ (-9413351325888239362357383187461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 436696083317234252711947403264 rfl
  have hInt80 : (-9413351325888239362357383187461 : Int) * 1099511627776 < ((-871422826189 : Int)+1) * 11877229891279421405690593280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11440533807962187152978645876735 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P07AtanValue.lo))) = N3.frac (-871422826189) 1099511627776 := root129_rdn_cert (-871422826189 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344439666847103220765027205120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-871422826187 : Int)-1) * 344439666847103220765027205120000 < (-272987188450288617861336315960043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185350838294173940567256577605631 rfl
  have hInt84 : (-272987188450288617861336315960043 : Int) * 1099511627776 ≤ (-871422826187 : Int) * 344439666847103220765027205120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159088828552929280197770627514368 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P07AtanValue.hi))) = N3.frac (-871422826187) 1099511627776 := root129_rup_cert (-871422826187 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082P07.g.lo = N3.frac (-871422826189) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-871422826189 : Int) * 1099511627776 = (-871422826189 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P07AtanValue.lo))) = q11EdgeS001G024082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082P07.g.hi = N3.frac (-871422826187) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-871422826187 : Int) * 1099511627776 = (-871422826187 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P07AtanValue.hi))) = q11EdgeS001G024082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082P07.l.lo = N3.frac (543116268789) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (543116268789 : Int) * 2199023255552 = (543116268789 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.lo) = q11EdgeS001G024082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082P07.l.hi = N3.frac (543116268791) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (543116268791 : Int) * 2199023255552 = (543116268791 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P07LogValue.hi) = q11EdgeS001G024082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082P07.a.lo = N3.frac (814919244049) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (814919244049 : Int) * 549755813888 = (814919244049 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G024082P07AtanValue.lo = q11EdgeS001G024082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082P07.a.hi = N3.frac (407459622025) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (407459622025 : Int) * 274877906944 = (407459622025 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G024082P07AtanValue.hi = q11EdgeS001G024082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082P07_exact : edge (q11EdgeS001G024082X - pinnedEdge 7) q11EdgeS001G024082Y = q11EdgeS001G024082P07 := by
  rw [q11EdgeS001G024082P07U_exact]
  exact q11EdgeS001G024082P07AtU_exact

end Li2Lean.P0.Q11Data
end
