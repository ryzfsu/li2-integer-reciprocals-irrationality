/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G037.Coordinates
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
def q11EdgeS004G037082P07U : Rat := ((489865819420120771387 : Rat) / 868890511747082205625)
def q11EdgeS004G037082P07LogArgument : Rat := ((1039334916444192494259099566956807917903769 : Rat) / 754970721404106400367158470711514781640625)
def q11EdgeS004G037082P07AtanArgument : Rat := ((489865819420120771387 : Rat) / 894072925106250000000)
theorem q11EdgeS004G037082P07U_exact : q11EdgeS004G037082X - pinnedEdge 7 = q11EdgeS004G037082P07U := by
  have hBridge1 : q11EdgeS004G037082X = N3.frac (11738941161084706021721) (6951124093976657645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (6951124093976657645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (868890511747082205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11738941161084706021721 : Int) * 32 - (36 : Int) * 6951124093976657645000) * (868890511747082205625 : Int) = (489865819420120771387 : Int) * 6951124093976657645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G037082X - pinnedEdge 7) = N3.frac (489865819420120771387) (868890511747082205625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G037082P07U = N3.frac (489865819420120771387) (868890511747082205625) := rfl
  have hInt9 : (868890511747082205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (868890511747082205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (489865819420120771387 : Int) * 868890511747082205625 = (489865819420120771387 : Int) * 868890511747082205625 := rfl
  have hBridge12 : (q11EdgeS004G037082X - pinnedEdge 7) = q11EdgeS004G037082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G037082P07LogArgument_exact : q11EdgeS004G037082P07U ^ 2 + q11EdgeS004G037082Y ^ 2 = q11EdgeS004G037082P07LogArgument := by
  have hBridge1 : q11EdgeS004G037082P07U = N3.frac (489865819420120771387) (868890511747082205625) := rfl
  have hInt2 : (868890511747082205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (868890511747082205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (754970721404106400367158470711514781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (489865819420120771387 : Int) * (489865819420120771387 : Int) * (754970721404106400367158470711514781640625 : Int) = (239968521036146372685310504456807917903769 : Int) * 868890511747082205625 * 868890511747082205625 := rfl
  have hBridge6 : (q11EdgeS004G037082P07U * q11EdgeS004G037082P07U) = N3.frac (239968521036146372685310504456807917903769) (754970721404106400367158470711514781640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07U ^ 2) = (q11EdgeS004G037082P07U * q11EdgeS004G037082P07U) := pow_two q11EdgeS004G037082P07U
  have hBridge8 : (q11EdgeS004G037082P07U ^ 2) = N3.frac (239968521036146372685310504456807917903769) (754970721404106400367158470711514781640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt10 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1430516680170000000 : Int) * (1430516680170000000 : Int) * (1932725046794512384939925685021477841 : Int) = (2046377972244598071228900000000000000 : Int) * 1390224818795331529 * 1390224818795331529 := rfl
  have hBridge14 : (q11EdgeS004G037082Y * q11EdgeS004G037082Y) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G037082Y ^ 2) = (q11EdgeS004G037082Y * q11EdgeS004G037082Y) := pow_two q11EdgeS004G037082Y
  have hBridge16 : (q11EdgeS004G037082Y ^ 2) = N3.frac (2046377972244598071228900000000000000) (1932725046794512384939925685021477841) := hBridge15.trans hBridge14
  have hInt17 : (754970721404106400367158470711514781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1932725046794512384939925685021477841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (754970721404106400367158470711514781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((239968521036146372685310504456807917903769 : Int) * 1932725046794512384939925685021477841 + (2046377972244598071228900000000000000 : Int) * 754970721404106400367158470711514781640625) * (754970721404106400367158470711514781640625 : Int) = (1039334916444192494259099566956807917903769 : Int) * 754970721404106400367158470711514781640625 * 1932725046794512384939925685021477841 := rfl
  have hBridge21 : ((q11EdgeS004G037082P07U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = N3.frac (1039334916444192494259099566956807917903769) (754970721404106400367158470711514781640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G037082P07LogArgument = N3.frac (1039334916444192494259099566956807917903769) (754970721404106400367158470711514781640625) := rfl
  have hInt23 : (754970721404106400367158470711514781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (754970721404106400367158470711514781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1039334916444192494259099566956807917903769 : Int) * 754970721404106400367158470711514781640625 = (1039334916444192494259099566956807917903769 : Int) * 754970721404106400367158470711514781640625 := rfl
  have hBridge26 : ((q11EdgeS004G037082P07U ^ 2) + (q11EdgeS004G037082Y ^ 2)) = q11EdgeS004G037082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G037082P07AtanArgument_exact : q11EdgeS004G037082P07U / q11EdgeS004G037082Y = q11EdgeS004G037082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G037082P07U = N3.frac (489865819420120771387) (868890511747082205625) := rfl
  have hBridge2 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
  have hInt3 : (868890511747082205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (894072925106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1430516680170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (489865819420120771387 : Int) * 1390224818795331529 * (894072925106250000000 : Int) = (489865819420120771387 : Int) * 868890511747082205625 * (1430516680170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G037082P07U / q11EdgeS004G037082Y) = N3.frac (489865819420120771387) (894072925106250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G037082P07AtanArgument = N3.frac (489865819420120771387) (894072925106250000000) := rfl
  have hInt10 : (894072925106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (894072925106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (489865819420120771387 : Int) * 894072925106250000000 = (489865819420120771387 : Int) * 894072925106250000000 := rfl
  have hBridge13 : (q11EdgeS004G037082P07U / q11EdgeS004G037082Y) = q11EdgeS004G037082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G037082P07LogK : Int := 1
def q11EdgeS004G037082P07LogDown : Rat := ((94603074777 : Rat) / 137438953472)
def q11EdgeS004G037082P07LogUp : Rat := ((756824598217 : Rat) / 1099511627776)
def q11EdgeS004G037082P07LogY : Rat := ((-42835878695 : Rat) / 232042028249)
theorem q11EdgeS004G037082P07LogK_exact : logRed q11EdgeS004G037082P07LogArgument = q11EdgeS004G037082P07LogK := by
  have hBridge1 : q11EdgeS004G037082P07LogArgument = N3.frac (1039334916444192494259099566956807917903769) (754970721404106400367158470711514781640625) := rfl
  have hInt2 : (754970721404106400367158470711514781640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (128781556731274434389942829075433846499704 : Int) * 1039334916444192494259099566956807917903769 + (-177287893040303714577374087602913259651303 : Int) * 754970721404106400367158470711514781640625 = 1 := rfl
  have hBridge4 : q11EdgeS004G037082P07LogArgument.num = (1039334916444192494259099566956807917903769 : Int) ∧ q11EdgeS004G037082P07LogArgument.den = (754970721404106400367158470711514781640625 : Nat) := N3.canonical hInt2 (128781556731274434389942829075433846499704) (-177287893040303714577374087602913259651303) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1039334916444192494259099566956807917903769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1039334916444192494259099566956807917903769 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1039334916444192494259099566956807917903769 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 139 ≤ 754970721404106400367158470711514781640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (754970721404106400367158470711514781640625 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 754970721404106400367158470711514781640625 = 139 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (754970721404106400367158470711514781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (754970721404106400367158470711514781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1039334916444192494259099566956807917903769 : Int) * 1 * (754970721404106400367158470711514781640625 : Int) = (1039334916444192494259099566956807917903769 : Int) * 754970721404106400367158470711514781640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G037082P07LogArgument / pow2z (0 : Int)) = N3.frac (1039334916444192494259099566956807917903769) (754970721404106400367158470711514781640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (754970721404106400367158470711514781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754970721404106400367158470711514781640624 rfl
  have hInt41 : (4 : Int) * 754970721404106400367158470711514781640625 < (1039334916444192494259099566956807917903769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98121863716151881308664818024364627148806 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G037082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (139 : Int) - 139 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G037082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G037082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1039334916444192494259099566956807917903769 : Int) - (Nat.log2 754970721404106400367158470711514781640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G037082P07LogArgument (0) he hBridge42
theorem q11EdgeS004G037082P07LogDown_exact : rdn (q11EdgeS004G037082P07LogArgument / pow2z q11EdgeS004G037082P07LogK) = q11EdgeS004G037082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G037082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P07LogArgument = N3.frac (1039334916444192494259099566956807917903769) (754970721404106400367158470711514781640625) := rfl
  have hInt10 : (754970721404106400367158470711514781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1509941442808212800734316941423029563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1039334916444192494259099566956807917903769 : Int) * 1 * (1509941442808212800734316941423029563281250 : Int) = (1039334916444192494259099566956807917903769 : Int) * 754970721404106400367158470711514781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P07LogArgument / pow2z q11EdgeS004G037082P07LogK) = N3.frac (1039334916444192494259099566956807917903769) (1509941442808212800734316941423029563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1509941442808212800734316941423029563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (756824598216 : Int) * 1509941442808212800734316941423029563281250 ≤ (1039334916444192494259099566956807917903769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 974043563926611009050219979516449059237744 rfl
  have hInt18 : (1039334916444192494259099566956807917903769 : Int) * 1099511627776 < ((756824598216 : Int)+1) * 1509941442808212800734316941423029563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 535897878881601791684096961906580504043505 rfl
  have hBridge19 : (rdn (q11EdgeS004G037082P07LogArgument / pow2z q11EdgeS004G037082P07LogK)) = N3.frac (756824598216) 1099511627776 := root129_rdn_cert (756824598216 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P07LogDown = N3.frac (94603074777) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (756824598216 : Int) * 137438953472 = (94603074777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G037082P07LogArgument / pow2z q11EdgeS004G037082P07LogK)) = q11EdgeS004G037082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P07LogUp_exact : rup (q11EdgeS004G037082P07LogArgument / pow2z q11EdgeS004G037082P07LogK) = q11EdgeS004G037082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G037082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G037082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G037082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P07LogArgument = N3.frac (1039334916444192494259099566956807917903769) (754970721404106400367158470711514781640625) := rfl
  have hInt10 : (754970721404106400367158470711514781640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1509941442808212800734316941423029563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1039334916444192494259099566956807917903769 : Int) * 1 * (1509941442808212800734316941423029563281250 : Int) = (1039334916444192494259099566956807917903769 : Int) * 754970721404106400367158470711514781640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P07LogArgument / pow2z q11EdgeS004G037082P07LogK) = N3.frac (1039334916444192494259099566956807917903769) (1509941442808212800734316941423029563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1509941442808212800734316941423029563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((756824598217 : Int)-1) * 1509941442808212800734316941423029563281250 < (1039334916444192494259099566956807917903769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 974043563926611009050219979516449059237743 rfl
  have hInt18 : (1039334916444192494259099566956807917903769 : Int) * 1099511627776 ≤ (756824598217 : Int) * 1509941442808212800734316941423029563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 535897878881601791684096961906580504043506 rfl
  have hBridge19 : (rup (q11EdgeS004G037082P07LogArgument / pow2z q11EdgeS004G037082P07LogK)) = N3.frac (756824598217) 1099511627776 := root129_rup_cert (756824598217 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G037082P07LogUp = N3.frac (756824598217) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (756824598217 : Int) * 1099511627776 = (756824598217 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G037082P07LogArgument / pow2z q11EdgeS004G037082P07LogK)) = q11EdgeS004G037082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G037082P07LogY_exact : logCoordinate q11EdgeS004G037082P07LogDown = q11EdgeS004G037082P07LogY := by
  have hBridge1 : q11EdgeS004G037082P07LogDown = N3.frac (94603074777) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((94603074777 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-42835878695 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G037082P07LogDown - (1 : Rat)) = N3.frac (-42835878695) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((94603074777 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (232042028249 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G037082P07LogDown + (1 : Rat)) = N3.frac (232042028249) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-42835878695 : Int) * 137438953472 * (232042028249 : Int) = (-42835878695 : Int) * 137438953472 * (232042028249 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G037082P07LogDown - (1 : Rat)) / (q11EdgeS004G037082P07LogDown + (1 : Rat))) = N3.frac (-42835878695) (232042028249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G037082P07LogDown = ((q11EdgeS004G037082P07LogDown - (1 : Rat)) / (q11EdgeS004G037082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G037082P07LogDown = N3.frac (-42835878695) (232042028249) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt23 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-42835878695 : Int) * 232042028249 = (-42835878695 : Int) * 232042028249 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G037082P07LogDown = q11EdgeS004G037082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G037082P07LogH0 : Rat := ((317254333277689478383266710011736137992853291856121383397928863052113112444873388296190384777686704862283884246625468 : Rat) / 313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693)
def q11EdgeS004G037082P07LogH1 : Rat := ((1982226484135512998973271215893779187612336935155428720638538661774219589148246021928139972871 : Rat) / 5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693)
def q11EdgeS004G037082P07LogH2 : Rat := ((110881517635414643146513253526168873836354401552793765750159105664009568 : Rat) / 540882781732453845934500956743790023037397537725161298435264651312373465)
def q11EdgeS004G037082P07LogH3 : Rat := ((294832727299753922811133413109736596720423760399 : Rat) / 2009092101600777476644242843922741048512560316693)
def q11EdgeS004G037082P07LogH4 : Rat := ((608792744145161648193236 : Rat) / 5330506784517061686594099)
def q11EdgeS004G037082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P07LogP1 : Rat := ((1834912503572754903025 : Rat) / 53843502873909714006001)
def q11EdgeS004G037082P07LogP2 : Rat := ((3366903895767635274758298222089177154150625 : Rat) / 2899122801732723631521273945054460387464012001)
def q11EdgeS004G037082P07LogP3 : Rat := ((6177974056671853462712728360441860269639656731591961698118140625 : Rat) / 156098926906913086849783825900083700732293661681143231871649250018001)
def q11EdgeS004G037082P07LogP4 : Rat := ((11336041843335279418635482850100499198858802366314267557171330280199904333665187890625 : Rat) / 8404913019526597175486579141538938228900147459562705699442745358379958205509515911072024001)
def q11EdgeS004G037082P07LogP5 : Rat := ((20800644919359844972919658887073325144160861823702499107926910085662866719192279360594690917488326181640625 : Rat) / 452549958321841507211308811033473401676415536449429032709257346360437348817280724581250749756556035097388930030001)
def q11EdgeS004G037082P07LogP6 : Rat := ((38167363444910477660597385458929542361786804572575245924316583249350421580770233130418517751425992270010506403969519707275390625 : Rat) / 24366874981489794487683304209751638670828732350301200908676234419749657447454950083889044713784738499127871055070433659405616298824036001)
theorem q11EdgeS004G037082P07LogH6_exact : hsum (q11EdgeS004G037082P07LogY ^ 2) 6 0 = q11EdgeS004G037082P07LogH6 := by
  have hBridge1 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt2 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge6 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge8 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G037082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G037082P07LogH5_exact : hsum (q11EdgeS004G037082P07LogY ^ 2) 5 1 = q11EdgeS004G037082P07LogH5 := by
  have hBridge1 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt2 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge6 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge8 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1834912503572754903025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 53843502873909714006001 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH6)) = q11EdgeS004G037082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P07LogY ^ 2) 5 0 q11EdgeS004G037082P07LogH6 q11EdgeS004G037082P07LogH5 q11EdgeS004G037082P07LogH6_exact hBridge32
theorem q11EdgeS004G037082P07LogH4_exact : hsum (q11EdgeS004G037082P07LogY ^ 2) 4 2 = q11EdgeS004G037082P07LogH4 := by
  have hBridge1 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt2 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge6 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge8 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P07LogH4 = N3.frac (608792744145161648193236) (5330506784517061686594099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (592278531613006854066011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1834912503572754903025 : Int) * (1 : Int) * (592278531613006854066011 : Int) = (1834912503572754903025 : Int) * 53843502873909714006001 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH5) = N3.frac (1834912503572754903025) (592278531613006854066011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (592278531613006854066011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5330506784517061686594099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 592278531613006854066011 + (1834912503572754903025 : Int) * 9) * (5330506784517061686594099 : Int) = (608792744145161648193236 : Int) * 9 * 592278531613006854066011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH5)) = N3.frac (608792744145161648193236) (5330506784517061686594099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5330506784517061686594099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5330506784517061686594099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (608792744145161648193236 : Int) * 5330506784517061686594099 = (608792744145161648193236 : Int) * 5330506784517061686594099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH5)) = q11EdgeS004G037082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P07LogY ^ 2) 4 1 q11EdgeS004G037082P07LogH5 q11EdgeS004G037082P07LogH4 q11EdgeS004G037082P07LogH5_exact hBridge32
theorem q11EdgeS004G037082P07LogH3_exact : hsum (q11EdgeS004G037082P07LogY ^ 2) 3 3 = q11EdgeS004G037082P07LogH3 := by
  have hBridge1 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt2 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge6 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge8 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P07LogH3 = N3.frac (294832727299753922811133413109736596720423760399) (2009092101600777476644242843922741048512560316693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P07LogH4 = N3.frac (608792744145161648193236) (5330506784517061686594099) := rfl
  have hInt19 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5330506784517061686594099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (287013157371539639520606120560391578358937188099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1834912503572754903025 : Int) * (608792744145161648193236 : Int) * (287013157371539639520606120560391578358937188099 : Int) = (1117081418316326184361041792763574051640938900 : Int) * 53843502873909714006001 * 5330506784517061686594099 := rfl
  have hBridge23 : ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH4) = N3.frac (1117081418316326184361041792763574051640938900) (287013157371539639520606120560391578358937188099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (287013157371539639520606120560391578358937188099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2009092101600777476644242843922741048512560316693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 287013157371539639520606120560391578358937188099 + (1117081418316326184361041792763574051640938900 : Int) * 7) * (2009092101600777476644242843922741048512560316693 : Int) = (294832727299753922811133413109736596720423760399 : Int) * 7 * 287013157371539639520606120560391578358937188099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH4)) = N3.frac (294832727299753922811133413109736596720423760399) (2009092101600777476644242843922741048512560316693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2009092101600777476644242843922741048512560316693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2009092101600777476644242843922741048512560316693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (294832727299753922811133413109736596720423760399 : Int) * 2009092101600777476644242843922741048512560316693 = (294832727299753922811133413109736596720423760399 : Int) * 2009092101600777476644242843922741048512560316693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH4)) = q11EdgeS004G037082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P07LogY ^ 2) 3 2 q11EdgeS004G037082P07LogH4 q11EdgeS004G037082P07LogH3 q11EdgeS004G037082P07LogH4_exact hBridge32
theorem q11EdgeS004G037082P07LogH2_exact : hsum (q11EdgeS004G037082P07LogY ^ 2) 2 4 = q11EdgeS004G037082P07LogH2 := by
  have hBridge1 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt2 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge6 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge8 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P07LogH2 = N3.frac (110881517635414643146513253526168873836354401552793765750159105664009568) (540882781732453845934500956743790023037397537725161298435264651312373465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P07LogH3 = N3.frac (294832727299753922811133413109736596720423760399) (2009092101600777476644242843922741048512560316693) := rfl
  have hInt19 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2009092101600777476644242843922741048512560316693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (108176556346490769186900191348758004607479507545032259687052930262474693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1834912503572754903025 : Int) * (294832727299753922811133413109736596720423760399 : Int) * (108176556346490769186900191348758004607479507545032259687052930262474693 : Int) = (540992257784774791922612435482173845774978801552301212621235080306975 : Int) * 53843502873909714006001 * 2009092101600777476644242843922741048512560316693 := rfl
  have hBridge23 : ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH3) = N3.frac (540992257784774791922612435482173845774978801552301212621235080306975) (108176556346490769186900191348758004607479507545032259687052930262474693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (108176556346490769186900191348758004607479507545032259687052930262474693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (540882781732453845934500956743790023037397537725161298435264651312373465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 108176556346490769186900191348758004607479507545032259687052930262474693 + (540992257784774791922612435482173845774978801552301212621235080306975 : Int) * 5) * (540882781732453845934500956743790023037397537725161298435264651312373465 : Int) = (110881517635414643146513253526168873836354401552793765750159105664009568 : Int) * 5 * 108176556346490769186900191348758004607479507545032259687052930262474693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH3)) = N3.frac (110881517635414643146513253526168873836354401552793765750159105664009568) (540882781732453845934500956743790023037397537725161298435264651312373465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (540882781732453845934500956743790023037397537725161298435264651312373465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (540882781732453845934500956743790023037397537725161298435264651312373465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110881517635414643146513253526168873836354401552793765750159105664009568 : Int) * 540882781732453845934500956743790023037397537725161298435264651312373465 = (110881517635414643146513253526168873836354401552793765750159105664009568 : Int) * 540882781732453845934500956743790023037397537725161298435264651312373465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH3)) = q11EdgeS004G037082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P07LogY ^ 2) 2 3 q11EdgeS004G037082P07LogH3 q11EdgeS004G037082P07LogH2 q11EdgeS004G037082P07LogH3_exact hBridge32
theorem q11EdgeS004G037082P07LogH1_exact : hsum (q11EdgeS004G037082P07LogY ^ 2) 1 5 = q11EdgeS004G037082P07LogH1 := by
  have hBridge1 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt2 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge6 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge8 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P07LogH1 = N3.frac (1982226484135512998973271215893779187612336935155428720638538661774219589148246021928139972871) (5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P07LogH2 = N3.frac (110881517635414643146513253526168873836354401552793765750159105664009568) (540882781732453845934500956743790023037397537725161298435264651312373465) := rfl
  have hInt19 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (540882781732453845934500956743790023037397537725161298435264651312373465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1834912503572754903025 : Int) * (110881517635414643146513253526168873836354401552793765750159105664009568 : Int) * (5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693 : Int) = (40691576624869051435871434198284456736402871996443704067264483988449243675547846470502428640 : Int) * 53843502873909714006001 * 540882781732453845934500956743790023037397537725161298435264651312373465 := rfl
  have hBridge23 : ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH2) = N3.frac (40691576624869051435871434198284456736402871996443704067264483988449243675547846470502428640) (5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693 + (40691576624869051435871434198284456736402871996443704067264483988449243675547846470502428640 : Int) * 3) * (5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693 : Int) = (1982226484135512998973271215893779187612336935155428720638538661774219589148246021928139972871 : Int) * 3 * 5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH2)) = N3.frac (1982226484135512998973271215893779187612336935155428720638538661774219589148246021928139972871) (5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1982226484135512998973271215893779187612336935155428720638538661774219589148246021928139972871 : Int) * 5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693 = (1982226484135512998973271215893779187612336935155428720638538661774219589148246021928139972871 : Int) * 5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH2)) = q11EdgeS004G037082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P07LogY ^ 2) 1 4 q11EdgeS004G037082P07LogH2 q11EdgeS004G037082P07LogH1 q11EdgeS004G037082P07LogH2_exact hBridge32
theorem q11EdgeS004G037082P07LogH0_exact : hsum (q11EdgeS004G037082P07LogY ^ 2) 0 6 = q11EdgeS004G037082P07LogH0 := by
  have hBridge1 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt2 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge6 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge8 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G037082P07LogH0 = N3.frac (317254333277689478383266710011736137992853291856121383397928863052113112444873388296190384777686704862283884246625468) (313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G037082P07LogH1 = N3.frac (1982226484135512998973271215893779187612336935155428720638538661774219589148246021928139972871) (5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693) := rfl
  have hInt19 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1834912503572754903025 : Int) * (1982226484135512998973271215893779187612336935155428720638538661774219589148246021928139972871 : Int) * (313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693 : Int) = (3637212160653313885829703965539070631097325096667063730413522024330029714497846161383615196393372539793355735834775 : Int) * 53843502873909714006001 * 5824604722531931842612199345086484192627802189476955049713822533357311036418094526372912632693 := rfl
  have hBridge23 : ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH1) = N3.frac (3637212160653313885829703965539070631097325096667063730413522024330029714497846161383615196393372539793355735834775) (313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693 + (3637212160653313885829703965539070631097325096667063730413522024330029714497846161383615196393372539793355735834775 : Int) * 1) * (313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693 : Int) = (317254333277689478383266710011736137992853291856121383397928863052113112444873388296190384777686704862283884246625468 : Int) * 1 * 313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH1)) = N3.frac (317254333277689478383266710011736137992853291856121383397928863052113112444873388296190384777686704862283884246625468) (313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (317254333277689478383266710011736137992853291856121383397928863052113112444873388296190384777686704862283884246625468 : Int) * 313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693 = (317254333277689478383266710011736137992853291856121383397928863052113112444873388296190384777686704862283884246625468 : Int) * 313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G037082P07LogY ^ 2) * q11EdgeS004G037082P07LogH1)) = q11EdgeS004G037082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G037082P07LogY ^ 2) 0 5 q11EdgeS004G037082P07LogH1 q11EdgeS004G037082P07LogH0 q11EdgeS004G037082P07LogH1_exact hBridge32
theorem q11EdgeS004G037082P07LogP0_exact : (q11EdgeS004G037082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P07LogP0 := by
  have hBridge1 : q11EdgeS004G037082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G037082P07LogP1_exact : (q11EdgeS004G037082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P07LogP1 := by
  have hBridge1 : q11EdgeS004G037082P07LogP1 = N3.frac (1834912503572754903025) (53843502873909714006001) := rfl
  have hBridge2 : q11EdgeS004G037082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt4 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge8 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge10 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1834912503572754903025 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 1 * 53843502873909714006001 := rfl
  have hBridge15 : (q11EdgeS004G037082P07LogP0 * (q11EdgeS004G037082P07LogY ^ 2)) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1834912503572754903025 : Int) * 53843502873909714006001 = (1834912503572754903025 : Int) * 53843502873909714006001 := rfl
  have hBridge19 : (q11EdgeS004G037082P07LogP0 * (q11EdgeS004G037082P07LogY ^ 2)) = q11EdgeS004G037082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P07LogY ^ 2) 0 q11EdgeS004G037082P07LogP0 q11EdgeS004G037082P07LogP1 q11EdgeS004G037082P07LogP0_exact hBridge19
theorem q11EdgeS004G037082P07LogP2_exact : (q11EdgeS004G037082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P07LogP2 := by
  have hBridge1 : q11EdgeS004G037082P07LogP2 = N3.frac (3366903895767635274758298222089177154150625) (2899122801732723631521273945054460387464012001) := rfl
  have hBridge2 : q11EdgeS004G037082P07LogP1 = N3.frac (1834912503572754903025) (53843502873909714006001) := rfl
  have hBridge3 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt4 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge8 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge10 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge9.trans hBridge8
  have hInt11 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2899122801732723631521273945054460387464012001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1834912503572754903025 : Int) * (1834912503572754903025 : Int) * (2899122801732723631521273945054460387464012001 : Int) = (3366903895767635274758298222089177154150625 : Int) * 53843502873909714006001 * 53843502873909714006001 := rfl
  have hBridge15 : (q11EdgeS004G037082P07LogP1 * (q11EdgeS004G037082P07LogY ^ 2)) = N3.frac (3366903895767635274758298222089177154150625) (2899122801732723631521273945054460387464012001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2899122801732723631521273945054460387464012001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2899122801732723631521273945054460387464012001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3366903895767635274758298222089177154150625 : Int) * 2899122801732723631521273945054460387464012001 = (3366903895767635274758298222089177154150625 : Int) * 2899122801732723631521273945054460387464012001 := rfl
  have hBridge19 : (q11EdgeS004G037082P07LogP1 * (q11EdgeS004G037082P07LogY ^ 2)) = q11EdgeS004G037082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P07LogY ^ 2) 1 q11EdgeS004G037082P07LogP1 q11EdgeS004G037082P07LogP2 q11EdgeS004G037082P07LogP1_exact hBridge19
theorem q11EdgeS004G037082P07LogP3_exact : (q11EdgeS004G037082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P07LogP3 := by
  have hBridge1 : q11EdgeS004G037082P07LogP3 = N3.frac (6177974056671853462712728360441860269639656731591961698118140625) (156098926906913086849783825900083700732293661681143231871649250018001) := rfl
  have hBridge2 : q11EdgeS004G037082P07LogP2 = N3.frac (3366903895767635274758298222089177154150625) (2899122801732723631521273945054460387464012001) := rfl
  have hBridge3 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt4 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge8 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge10 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge9.trans hBridge8
  have hInt11 : (2899122801732723631521273945054460387464012001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (156098926906913086849783825900083700732293661681143231871649250018001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3366903895767635274758298222089177154150625 : Int) * (1834912503572754903025 : Int) * (156098926906913086849783825900083700732293661681143231871649250018001 : Int) = (6177974056671853462712728360441860269639656731591961698118140625 : Int) * 2899122801732723631521273945054460387464012001 * 53843502873909714006001 := rfl
  have hBridge15 : (q11EdgeS004G037082P07LogP2 * (q11EdgeS004G037082P07LogY ^ 2)) = N3.frac (6177974056671853462712728360441860269639656731591961698118140625) (156098926906913086849783825900083700732293661681143231871649250018001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (156098926906913086849783825900083700732293661681143231871649250018001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (156098926906913086849783825900083700732293661681143231871649250018001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6177974056671853462712728360441860269639656731591961698118140625 : Int) * 156098926906913086849783825900083700732293661681143231871649250018001 = (6177974056671853462712728360441860269639656731591961698118140625 : Int) * 156098926906913086849783825900083700732293661681143231871649250018001 := rfl
  have hBridge19 : (q11EdgeS004G037082P07LogP2 * (q11EdgeS004G037082P07LogY ^ 2)) = q11EdgeS004G037082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P07LogY ^ 2) 2 q11EdgeS004G037082P07LogP2 q11EdgeS004G037082P07LogP3 q11EdgeS004G037082P07LogP2_exact hBridge19
theorem q11EdgeS004G037082P07LogP4_exact : (q11EdgeS004G037082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P07LogP4 := by
  have hBridge1 : q11EdgeS004G037082P07LogP4 = N3.frac (11336041843335279418635482850100499198858802366314267557171330280199904333665187890625) (8404913019526597175486579141538938228900147459562705699442745358379958205509515911072024001) := rfl
  have hBridge2 : q11EdgeS004G037082P07LogP3 = N3.frac (6177974056671853462712728360441860269639656731591961698118140625) (156098926906913086849783825900083700732293661681143231871649250018001) := rfl
  have hBridge3 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt4 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge8 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge10 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge9.trans hBridge8
  have hInt11 : (156098926906913086849783825900083700732293661681143231871649250018001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8404913019526597175486579141538938228900147459562705699442745358379958205509515911072024001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6177974056671853462712728360441860269639656731591961698118140625 : Int) * (1834912503572754903025 : Int) * (8404913019526597175486579141538938228900147459562705699442745358379958205509515911072024001 : Int) = (11336041843335279418635482850100499198858802366314267557171330280199904333665187890625 : Int) * 156098926906913086849783825900083700732293661681143231871649250018001 * 53843502873909714006001 := rfl
  have hBridge15 : (q11EdgeS004G037082P07LogP3 * (q11EdgeS004G037082P07LogY ^ 2)) = N3.frac (11336041843335279418635482850100499198858802366314267557171330280199904333665187890625) (8404913019526597175486579141538938228900147459562705699442745358379958205509515911072024001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8404913019526597175486579141538938228900147459562705699442745358379958205509515911072024001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8404913019526597175486579141538938228900147459562705699442745358379958205509515911072024001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11336041843335279418635482850100499198858802366314267557171330280199904333665187890625 : Int) * 8404913019526597175486579141538938228900147459562705699442745358379958205509515911072024001 = (11336041843335279418635482850100499198858802366314267557171330280199904333665187890625 : Int) * 8404913019526597175486579141538938228900147459562705699442745358379958205509515911072024001 := rfl
  have hBridge19 : (q11EdgeS004G037082P07LogP3 * (q11EdgeS004G037082P07LogY ^ 2)) = q11EdgeS004G037082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P07LogY ^ 2) 3 q11EdgeS004G037082P07LogP3 q11EdgeS004G037082P07LogP4 q11EdgeS004G037082P07LogP3_exact hBridge19
theorem q11EdgeS004G037082P07LogP5_exact : (q11EdgeS004G037082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P07LogP5 := by
  have hBridge1 : q11EdgeS004G037082P07LogP5 = N3.frac (20800644919359844972919658887073325144160861823702499107926910085662866719192279360594690917488326181640625) (452549958321841507211308811033473401676415536449429032709257346360437348817280724581250749756556035097388930030001) := rfl
  have hBridge2 : q11EdgeS004G037082P07LogP4 = N3.frac (11336041843335279418635482850100499198858802366314267557171330280199904333665187890625) (8404913019526597175486579141538938228900147459562705699442745358379958205509515911072024001) := rfl
  have hBridge3 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt4 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge8 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge10 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge9.trans hBridge8
  have hInt11 : (8404913019526597175486579141538938228900147459562705699442745358379958205509515911072024001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (452549958321841507211308811033473401676415536449429032709257346360437348817280724581250749756556035097388930030001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11336041843335279418635482850100499198858802366314267557171330280199904333665187890625 : Int) * (1834912503572754903025 : Int) * (452549958321841507211308811033473401676415536449429032709257346360437348817280724581250749756556035097388930030001 : Int) = (20800644919359844972919658887073325144160861823702499107926910085662866719192279360594690917488326181640625 : Int) * 8404913019526597175486579141538938228900147459562705699442745358379958205509515911072024001 * 53843502873909714006001 := rfl
  have hBridge15 : (q11EdgeS004G037082P07LogP4 * (q11EdgeS004G037082P07LogY ^ 2)) = N3.frac (20800644919359844972919658887073325144160861823702499107926910085662866719192279360594690917488326181640625) (452549958321841507211308811033473401676415536449429032709257346360437348817280724581250749756556035097388930030001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (452549958321841507211308811033473401676415536449429032709257346360437348817280724581250749756556035097388930030001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (452549958321841507211308811033473401676415536449429032709257346360437348817280724581250749756556035097388930030001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20800644919359844972919658887073325144160861823702499107926910085662866719192279360594690917488326181640625 : Int) * 452549958321841507211308811033473401676415536449429032709257346360437348817280724581250749756556035097388930030001 = (20800644919359844972919658887073325144160861823702499107926910085662866719192279360594690917488326181640625 : Int) * 452549958321841507211308811033473401676415536449429032709257346360437348817280724581250749756556035097388930030001 := rfl
  have hBridge19 : (q11EdgeS004G037082P07LogP4 * (q11EdgeS004G037082P07LogY ^ 2)) = q11EdgeS004G037082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P07LogY ^ 2) 4 q11EdgeS004G037082P07LogP4 q11EdgeS004G037082P07LogP5 q11EdgeS004G037082P07LogP4_exact hBridge19
theorem q11EdgeS004G037082P07LogP6_exact : (q11EdgeS004G037082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P07LogP6 := by
  have hBridge1 : q11EdgeS004G037082P07LogP6 = N3.frac (38167363444910477660597385458929542361786804572575245924316583249350421580770233130418517751425992270010506403969519707275390625) (24366874981489794487683304209751638670828732350301200908676234419749657447454950083889044713784738499127871055070433659405616298824036001) := rfl
  have hBridge2 : q11EdgeS004G037082P07LogP5 = N3.frac (20800644919359844972919658887073325144160861823702499107926910085662866719192279360594690917488326181640625) (452549958321841507211308811033473401676415536449429032709257346360437348817280724581250749756556035097388930030001) := rfl
  have hBridge3 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hInt4 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge8 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge10 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge9.trans hBridge8
  have hInt11 : (452549958321841507211308811033473401676415536449429032709257346360437348817280724581250749756556035097388930030001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24366874981489794487683304209751638670828732350301200908676234419749657447454950083889044713784738499127871055070433659405616298824036001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20800644919359844972919658887073325144160861823702499107926910085662866719192279360594690917488326181640625 : Int) * (1834912503572754903025 : Int) * (24366874981489794487683304209751638670828732350301200908676234419749657447454950083889044713784738499127871055070433659405616298824036001 : Int) = (38167363444910477660597385458929542361786804572575245924316583249350421580770233130418517751425992270010506403969519707275390625 : Int) * 452549958321841507211308811033473401676415536449429032709257346360437348817280724581250749756556035097388930030001 * 53843502873909714006001 := rfl
  have hBridge15 : (q11EdgeS004G037082P07LogP5 * (q11EdgeS004G037082P07LogY ^ 2)) = N3.frac (38167363444910477660597385458929542361786804572575245924316583249350421580770233130418517751425992270010506403969519707275390625) (24366874981489794487683304209751638670828732350301200908676234419749657447454950083889044713784738499127871055070433659405616298824036001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24366874981489794487683304209751638670828732350301200908676234419749657447454950083889044713784738499127871055070433659405616298824036001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24366874981489794487683304209751638670828732350301200908676234419749657447454950083889044713784738499127871055070433659405616298824036001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38167363444910477660597385458929542361786804572575245924316583249350421580770233130418517751425992270010506403969519707275390625 : Int) * 24366874981489794487683304209751638670828732350301200908676234419749657447454950083889044713784738499127871055070433659405616298824036001 = (38167363444910477660597385458929542361786804572575245924316583249350421580770233130418517751425992270010506403969519707275390625 : Int) * 24366874981489794487683304209751638670828732350301200908676234419749657447454950083889044713784738499127871055070433659405616298824036001 := rfl
  have hBridge19 : (q11EdgeS004G037082P07LogP5 * (q11EdgeS004G037082P07LogY ^ 2)) = q11EdgeS004G037082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P07LogY ^ 2) 5 q11EdgeS004G037082P07LogP5 q11EdgeS004G037082P07LogP6 q11EdgeS004G037082P07LogP5_exact hBridge19
def q11EdgeS004G037082P07LogPositive : QI := ⟨((43933366801 : Rat) / 137438953472), ((351466935727 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082P07LogPositive_exact : logPos q11EdgeS004G037082P07LogArgument q11EdgeS004G037082P07LogK = q11EdgeS004G037082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G037082P07LogArgument q11EdgeS004G037082P07LogK q11EdgeS004G037082P07LogDown q11EdgeS004G037082P07LogUp q11EdgeS004G037082P07LogY q11EdgeS004G037082P07LogH0 q11EdgeS004G037082P07LogP6 q11EdgeS004G037082P07LogPositive
    q11EdgeS004G037082P07LogDown_exact q11EdgeS004G037082P07LogUp_exact q11EdgeS004G037082P07LogY_exact q11EdgeS004G037082P07LogH0_exact q11EdgeS004G037082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P07LogDown = N3.frac (94603074777) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G037082P07LogUp = N3.frac (756824598217) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082P07LogY = N3.frac (-42835878695) (232042028249) := rfl
  have hBridge7 : q11EdgeS004G037082P07LogH0 = N3.frac (317254333277689478383266710011736137992853291856121383397928863052113112444873388296190384777686704862283884246625468) (313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693) := rfl
  have hBridge8 : q11EdgeS004G037082P07LogP6 = N3.frac (38167363444910477660597385458929542361786804572575245924316583249350421580770233130418517751425992270010506403969519707275390625) (24366874981489794487683304209751638670828732350301200908676234419749657447454950083889044713784738499127871055070433659405616298824036001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (94603074777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94603074776 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G037082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (232042028249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232042028248 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-42835878695 : Int) * 1 < (0 : Int) * 232042028249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42835878694 rfl
  have hBridge16 : q11EdgeS004G037082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G037082P07LogY) = N3.frac (42835878695) (232042028249) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-42835878695) (232042028249))
  have hInt18 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-42835878695 : Int) * (317254333277689478383266710011736137992853291856121383397928863052113112444873388296190384777686704862283884246625468 : Int) * (72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557 : Int) = (-13589868135746208245903437507894471233409644386880246972429267691939584748107491335689244052962362232195059146241870010345604260 : Int) * 232042028249 * 313617121117036164497437006046197067361755966759454319667515341027783082730375542134806769581293332322490528510790693 := rfl
  have hBridge22 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogH0) = N3.frac (-13589868135746208245903437507894471233409644386880246972429267691939584748107491335689244052962362232195059146241870010345604260) (72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13589868135746208245903437507894471233409644386880246972429267691939584748107491335689244052962362232195059146241870010345604260 : Int) * (72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557 : Int) = (-27179736271492416491806875015788942466819288773760493944858535383879169496214982671378488105924724464390118292483740020691208520 : Int) * 1 * 72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogH0)) = N3.frac (-27179736271492416491806875015788942466819288773760493944858535383879169496214982671378488105924724464390118292483740020691208520) (72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24366874981489794487683304209751638670828732350301200908676234419749657447454950083889044713784738499127871055070433659405616298824036001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5654139092794706244616213758004850361730481524269451424909675256422496136930414760520666633257662410519707317223883001880478461760981787224234992249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42835878695 : Int) * (38167363444910477660597385458929542361786804572575245924316583249350421580770233130418517751425992270010506403969519707275390625 : Int) * (5654139092794706244616213758004850361730481524269451424909675256422496136930414760520666633257662410519707317223883001880478461760981787224234992249 : Int) = (1634932550634162536203856984752862781161363364122504558173818310846043596380983851041477740981787968148177738695959012658260541771240234375 : Int) * 232042028249 * 24366874981489794487683304209751638670828732350301200908676234419749657447454950083889044713784738499127871055070433659405616298824036001 := rfl
  have hBridge32 : ((-q11EdgeS004G037082P07LogY) * q11EdgeS004G037082P07LogP6) = N3.frac (1634932550634162536203856984752862781161363364122504558173818310846043596380983851041477740981787968148177738695959012658260541771240234375) (5654139092794706244616213758004850361730481524269451424909675256422496136930414760520666633257662410519707317223883001880478461760981787224234992249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (232042028249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-42835878695 : Int) * (-42835878695 : Int) * (53843502873909714006001 : Int) = (1834912503572754903025 : Int) * 232042028249 * 232042028249 := rfl
  have hBridge37 : (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) = N3.frac (1834912503572754903025) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G037082P07LogY ^ 2) = (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogY) := pow_two q11EdgeS004G037082P07LogY
  have hBridge39 : (q11EdgeS004G037082P07LogY ^ 2) = N3.frac (1834912503572754903025) (53843502873909714006001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 53843502873909714006001 - (1834912503572754903025 : Int) * 1) * (53843502873909714006001 : Int) = (52008590370336959102976 : Int) * 1 * 53843502873909714006001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G037082P07LogY ^ 2)) = N3.frac (52008590370336959102976) (53843502873909714006001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5654139092794706244616213758004850361730481524269451424909675256422496136930414760520666633257662410519707317223883001880478461760981787224234992249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (53843502873909714006001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5461453811107066756095738373825534034945231866574137560945375322599142328005365470691473868182644362328629802701663746907993972562664102778082689024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (52008590370336959102976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1634932550634162536203856984752862781161363364122504558173818310846043596380983851041477740981787968148177738695959012658260541771240234375 : Int) * 53843502873909714006001 * (5461453811107066756095738373825534034945231866574137560945375322599142328005365470691473868182644362328629802701663746907993972562664102778082689024 : Int) = (1634932550634162536203856984752862781161363364122504558173818310846043596380983851041477740981787968148177738695959012658260541771240234375 : Int) * 5654139092794706244616213758004850361730481524269451424909675256422496136930414760520666633257662410519707317223883001880478461760981787224234992249 * (52008590370336959102976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G037082P07LogY) * q11EdgeS004G037082P07LogP6) / ((1 : Rat) - (q11EdgeS004G037082P07LogY ^ 2))) = N3.frac (1634932550634162536203856984752862781161363364122504558173818310846043596380983851041477740981787968148177738695959012658260541771240234375) (5461453811107066756095738373825534034945231866574137560945375322599142328005365470691473868182644362328629802701663746907993972562664102778082689024) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5461453811107066756095738373825534034945231866574137560945375322599142328005365470691473868182644362328629802701663746907993972562664102778082689024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2730726905553533378047869186912767017472615933287068780472687661299571164002682735345736934091322181164314901350831873453996986281332051389041344512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1634932550634162536203856984752862781161363364122504558173818310846043596380983851041477740981787968148177738695959012658260541771240234375 : Int) * (2730726905553533378047869186912767017472615933287068780472687661299571164002682735345736934091322181164314901350831873453996986281332051389041344512 : Int) = (1634932550634162536203856984752862781161363364122504558173818310846043596380983851041477740981787968148177738695959012658260541771240234375 : Int) * 1 * 5461453811107066756095738373825534034945231866574137560945375322599142328005365470691473868182644362328629802701663746907993972562664102778082689024 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G037082P07LogY) * q11EdgeS004G037082P07LogP6) / ((1 : Rat) - (q11EdgeS004G037082P07LogY ^ 2)))) = N3.frac (1634932550634162536203856984752862781161363364122504558173818310846043596380983851041477740981787968148177738695959012658260541771240234375) (2730726905553533378047869186912767017472615933287068780472687661299571164002682735345736934091322181164314901350831873453996986281332051389041344512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G037082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G037082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G037082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G037082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((756824598217 : Int) * 137438953472 - (94603074777 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G037082P07LogUp - q11EdgeS004G037082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (756824598216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (94603074777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (756824598216 : Int) = (1 : Int) * 1099511627776 * (94603074777 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G037082P07LogUp - q11EdgeS004G037082P07LogDown) / q11EdgeS004G037082P07LogDown) = N3.frac (1) (756824598216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2730726905553533378047869186912767017472615933287068780472687661299571164002682735345736934091322181164314901350831873453996986281332051389041344512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (70088657242540690036561975797427686781797142287701432032132316640022326542735523540540581308343935983217415801338018085319255981220855985652061175808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27179736271492416491806875015788942466819288773760493944858535383879169496214982671378488105924724464390118292483740020691208520 : Int) * 2730726905553533378047869186912767017472615933287068780472687661299571164002682735345736934091322181164314901350831873453996986281332051389041344512 - (1634932550634162536203856984752862781161363364122504558173818310846043596380983851041477740981787968148177738695959012658260541771240234375 : Int) * 72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557) * (70088657242540690036561975797427686781797142287701432032132316640022326542735523540540581308343935983217415801338018085319255981220855985652061175808 : Int) = (-26177403192293614307702441379377148249231842763508478832035275834317792933837588973352447982641544319738831822768627532760322769661495640691250618505 : Int) * 72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557 * 2730726905553533378047869186912767017472615933287068780472687661299571164002682735345736934091322181164314901350831873453996986281332051389041344512 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P07LogY) * q11EdgeS004G037082P07LogP6) / ((1 : Rat) - (q11EdgeS004G037082P07LogY ^ 2))))) = N3.frac (-26177403192293614307702441379377148249231842763508478832035275834317792933837588973352447982641544319738831822768627532760322769661495640691250618505) (70088657242540690036561975797427686781797142287701432032132316640022326542735523540540581308343935983217415801338018085319255981220855985652061175808) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G037082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (70088657242540690036561975797427686781797142287701432032132316640022326542735523540540581308343935983217415801338018085319255981220855985652061175808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (33420876141805977838784206293786853209398814338541713729921491928111232062690507669706621793910949699028690243405350725803020468340328209711104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-26177403192293614307702441379377148249231842763508478832035275834317792933837588973352447982641544319738831822768627532760322769661495640691250618505 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 70088657242540690036561975797427686781797142287701432032132316640022326542735523540540581308343935983217415801338018085319255981220855985652061175808) * (33420876141805977838784206293786853209398814338541713729921491928111232062690507669706621793910949699028690243405350725803020468340328209711104000000000000000000000 : Int) = (10683227522185256906838938587939018572941605154507865555101519787086049544134620712450564493800758610379476158520973176923313356785538834849613281723661102786838243 : Int) * 70088657242540690036561975797427686781797142287701432032132316640022326542735523540540581308343935983217415801338018085319255981220855985652061175808 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P07LogY) * q11EdgeS004G037082P07LogP6) / ((1 : Rat) - (q11EdgeS004G037082P07LogY ^ 2))))) + ((q11EdgeS004G037082P07LogK : Rat) * L2.lo)) = N3.frac (10683227522185256906838938587939018572941605154507865555101519787086049544134620712450564493800758610379476158520973176923313356785538834849613281723661102786838243) (33420876141805977838784206293786853209398814338541713729921491928111232062690507669706621793910949699028690243405350725803020468340328209711104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2730726905553533378047869186912767017472615933287068780472687661299571164002682735345736934091322181164314901350831873453996986281332051389041344512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (210265971727622070109685927392283060345391426863104296096396949920066979628206570621621743925031807949652247404014054255957767943662567956956183527424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27179736271492416491806875015788942466819288773760493944858535383879169496214982671378488105924724464390118292483740020691208520 : Int) * 2730726905553533378047869186912767017472615933287068780472687661299571164002682735345736934091322181164314901350831873453996986281332051389041344512 + (1634932550634162536203856984752862781161363364122504558173818310846043596380983851041477740981787968148177738695959012658260541771240234375 : Int) * 72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557) * (210265971727622070109685927392283060345391426863104296096396949920066979628206570621621743925031807949652247404014054255957767943662567956956183527424 : Int) = (-78532209325101230125446293562737469095754659991675478421240125544185358931222053077385830887537060848021148373486510839103280359612363489302755761765 : Int) * 72772352877609360117468888645069643703777533941041604232114671050409710776766105598423522193338901320730691994735833886432286557 * 2730726905553533378047869186912767017472615933287068780472687661299571164002682735345736934091322181164314901350831873453996986281332051389041344512 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P07LogY) * q11EdgeS004G037082P07LogP6) / ((1 : Rat) - (q11EdgeS004G037082P07LogY ^ 2))))) = N3.frac (-78532209325101230125446293562737469095754659991675478421240125544185358931222053077385830887537060848021148373486510839103280359612363489302755761765) (210265971727622070109685927392283060345391426863104296096396949920066979628206570621621743925031807949652247404014054255957767943662567956956183527424) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (210265971727622070109685927392283060345391426863104296096396949920066979628206570621621743925031807949652247404014054255957767943662567956956183527424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (756824598216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (210265971727622070109685927392283060345391426863104296096396949920066979628206570621621743925031807949652247404014054255957767943662567956956183527424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-78532209325101230125446293562737469095754659991675478421240125544185358931222053077385830887537060848021148373486510839103280359612363489302755761765 : Int) * 756824598216 + (1 : Int) * 210265971727622070109685927392283060345391426863104296096396949920066979628206570621621743925031807949652247404014054255957767943662567956956183527424) * (210265971727622070109685927392283060345391426863104296096396949920066979628206570621621743925031807949652247404014054255957767943662567956956183527424 : Int) = (-78532209324823403569302023613965899677951957883808725692407855604316640971148001810552916060704606148485574355515746813378089772322127712519808704101 : Int) * 210265971727622070109685927392283060345391426863104296096396949920066979628206570621621743925031807949652247404014054255957767943662567956956183527424 * 756824598216 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P07LogY) * q11EdgeS004G037082P07LogP6) / ((1 : Rat) - (q11EdgeS004G037082P07LogY ^ 2))))) + ((q11EdgeS004G037082P07LogUp - q11EdgeS004G037082P07LogDown) / q11EdgeS004G037082P07LogDown)) = N3.frac (-78532209324823403569302023613965899677951957883808725692407855604316640971148001810552916060704606148485574355515746813378089772322127712519808704101) (210265971727622070109685927392283060345391426863104296096396949920066979628206570621621743925031807949652247404014054255957767943662567956956183527424) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G037082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (210265971727622070109685927392283060345391426863104296096396949920066979628206570621621743925031807949652247404014054255957767943662567956956183527424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (100262628425417933516352618881360559628196443015625141189764475784333696188071523009119865381732849097086070730216052177409061405020984629133312000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-78532209324823403569302023613965899677951957883808725692407855604316640971148001810552916060704606148485574355515746813378089772322127712519808704101 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 210265971727622070109685927392283060345391426863104296096396949920066979628206570621621743925031807949652247404014054255957767943662567956956183527424) * (100262628425417933516352618881360559628196443015625141189764475784333696188071523009119865381732849097086070730216052177409061405020984629133312000000000000000000000 : Int) = (32049682686746123806042121748263184153889730326208320454540324496784730456926434683082520272616376373851852613019416529009710379836507930544619321030464437032616791 : Int) * 210265971727622070109685927392283060345391426863104296096396949920066979628206570621621743925031807949652247404014054255957767943662567956956183527424 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P07LogY) * q11EdgeS004G037082P07LogP6) / ((1 : Rat) - (q11EdgeS004G037082P07LogY ^ 2))))) + ((q11EdgeS004G037082P07LogUp - q11EdgeS004G037082P07LogDown) / q11EdgeS004G037082P07LogDown)) + ((q11EdgeS004G037082P07LogK : Rat) * L2.hi)) = N3.frac (32049682686746123806042121748263184153889730326208320454540324496784730456926434683082520272616376373851852613019416529009710379836507930544619321030464437032616791) (100262628425417933516352618881360559628196443015625141189764475784333696188071523009119865381732849097086070730216052177409061405020984629133312000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (33420876141805977838784206293786853209398814338541713729921491928111232062690507669706621793910949699028690243405350725803020468340328209711104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (351466934408 : Int) * 33420876141805977838784206293786853209398814338541713729921491928111232062690507669706621793910949699028690243405350725803020468340328209711104000000000000000000000 ≤ (10683227522185256906838938587939018572941605154507865555101519787086049544134620712450564493800758610379476158520973176923313356785538834849613281723661102786838243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29261254540957921560204517278423503790004834798803811543483427347128369669886825865178509060481585028480672292540920368138883739036077354825458139331766509337837568 rfl
  have hInt115 : (10683227522185256906838938587939018572941605154507865555101519787086049544134620712450564493800758610379476158520973176923313356785538834849613281723661102786838243 : Int) * 1099511627776 < ((351466934408 : Int)+1) * 33420876141805977838784206293786853209398814338541713729921491928111232062690507669706621793910949699028690243405350725803020468340328209711104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4159621600848056278579689015363349419393979539737902186438064580982862392803681804528112733429364670548017950864430357664136729304250854885645860668233490662162431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P07LogY) * q11EdgeS004G037082P07LogP6) / ((1 : Rat) - (q11EdgeS004G037082P07LogY ^ 2))))) + ((q11EdgeS004G037082P07LogK : Rat) * L2.lo))) = N3.frac (351466934408) 1099511627776 := root129_rdn_cert (351466934408 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (100262628425417933516352618881360559628196443015625141189764475784333696188071523009119865381732849097086070730216052177409061405020984629133312000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((351466935727 : Int)-1) * 100262628425417933516352618881360559628196443015625141189764475784333696188071523009119865381732849097086070730216052177409061405020984629133312000000000000000000000 < (32049682686746123806042121748263184153889730326208320454540324496784730456926434683082520272616376373851852613019416529009710379836507930544619321030464437032616791 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92330262960150717126698679621436978304438784794042217720532427087643266942942716325679537100111634387482581374333650995864425135815824074961350847011943077239586815 rfl
  have hInt119 : (32049682686746123806042121748263184153889730326208320454540324496784730456926434683082520272616376373851852613019416529009710379836507930544619321030464437032616791 : Int) * 1099511627776 ≤ (351466935727 : Int) * 100262628425417933516352618881360559628196443015625141189764475784333696188071523009119865381732849097086070730216052177409061405020984629133312000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7932365465267216389653939259923581323757658221582923469232048696690429245128806683440328281621214709603489355882401181544636269205160554171961152988056922760413184 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P07LogY) * q11EdgeS004G037082P07LogP6) / ((1 : Rat) - (q11EdgeS004G037082P07LogY ^ 2))))) + ((q11EdgeS004G037082P07LogUp - q11EdgeS004G037082P07LogDown) / q11EdgeS004G037082P07LogDown)) + ((q11EdgeS004G037082P07LogK : Rat) * L2.hi))) = N3.frac (351466935727) 1099511627776 := root129_rup_cert (351466935727 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G037082P07LogPositive.lo = N3.frac (43933366801) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G037082P07LogPositive.hi = N3.frac (351466935727) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (351466934408 : Int) * 137438953472 = (43933366801 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G037082P07LogY) * q11EdgeS004G037082P07LogP6) / ((1 : Rat) - (q11EdgeS004G037082P07LogY ^ 2))))) + ((q11EdgeS004G037082P07LogK : Rat) * L2.lo))) = q11EdgeS004G037082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (351466935727 : Int) * 1099511627776 = (351466935727 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G037082P07LogY * q11EdgeS004G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G037082P07LogY) * q11EdgeS004G037082P07LogP6) / ((1 : Rat) - (q11EdgeS004G037082P07LogY ^ 2))))) + ((q11EdgeS004G037082P07LogUp - q11EdgeS004G037082P07LogDown) / q11EdgeS004G037082P07LogDown)) + ((q11EdgeS004G037082P07LogK : Rat) * L2.hi))) = q11EdgeS004G037082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G037082P07LogValue : QI := ⟨((43933366801 : Rat) / 137438953472), ((351466935727 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G037082P07LogValue_exact : logI q11EdgeS004G037082P07LogArgument = q11EdgeS004G037082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G037082P07LogArgument q11EdgeS004G037082P07LogK q11EdgeS004G037082P07LogPositive q11EdgeS004G037082P07LogValue q11EdgeS004G037082P07LogK_exact q11EdgeS004G037082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P07LogArgument = N3.frac (1039334916444192494259099566956807917903769) (754970721404106400367158470711514781640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (754970721404106400367158470711514781640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754970721404106400367158470711514781640624 rfl
  have hInt7 : (0 : Int) * 754970721404106400367158470711514781640625 < (1039334916444192494259099566956807917903769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1039334916444192494259099566956807917903768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G037082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P07LogPositive.lo = N3.frac (43933366801) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G037082P07LogPositive.hi = N3.frac (351466935727) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G037082P07LogValue.lo = N3.frac (43933366801) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G037082P07LogValue.hi = N3.frac (351466935727) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (43933366801 : Int) * 137438953472 = (43933366801 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G037082P07LogPositive.lo = q11EdgeS004G037082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (351466935727 : Int) * 1099511627776 = (351466935727 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G037082P07LogPositive.hi = q11EdgeS004G037082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G037082P07AtanMagnitude : Rat := ((489865819420120771387 : Rat) / 894072925106250000000)
def q11EdgeS004G037082P07AtanReduced : Rat := ((489865819420120771387 : Rat) / 894072925106250000000)
def q11EdgeS004G037082P07AtanRatio : Rat := ((85658713733991542774 : Rat) / 2278011669632620771387)
def q11EdgeS004G037082P07AtanDown : Rat := ((20672139881 : Rat) / 549755813888)
def q11EdgeS004G037082P07AtanUp : Rat := ((41344279763 : Rat) / 1099511627776)
def q11EdgeS004G037082P07AtanIndex : Nat := 2
theorem q11EdgeS004G037082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G037082P07AtanArgument = q11EdgeS004G037082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G037082P07AtanArgument = N3.frac (489865819420120771387) (894072925106250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (894072925106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894072925106249999999 rfl
  have hInt5 : (0 : Int) * 894072925106250000000 ≤ (489865819420120771387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 489865819420120771387 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G037082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P07AtanMagnitude = N3.frac (489865819420120771387) (894072925106250000000) := rfl
  have hInt8 : (894072925106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (894072925106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (489865819420120771387 : Int) * 894072925106250000000 = (489865819420120771387 : Int) * 894072925106250000000 := rfl
  have hBridge11 : q11EdgeS004G037082P07AtanArgument = q11EdgeS004G037082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G037082P07AtanMagnitude = q11EdgeS004G037082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G037082P07AtanMagnitude = N3.frac (489865819420120771387) (894072925106250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (894072925106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894072925106249999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (489865819420120771387 : Int) * 1 ≤ (1 : Int) * 894072925106250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 404207105686129228613 rfl
  have hBridge6 : q11EdgeS004G037082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G037082P07AtanReduced = N3.frac (489865819420120771387) (894072925106250000000) := rfl
  have hInt8 : (894072925106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (894072925106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (489865819420120771387 : Int) * 894072925106250000000 = (489865819420120771387 : Int) * 894072925106250000000 := rfl
  have hBridge11 : q11EdgeS004G037082P07AtanMagnitude = q11EdgeS004G037082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G037082P07AtanIndex_exact : atIdx q11EdgeS004G037082P07AtanReduced = q11EdgeS004G037082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G037082P07AtanReduced = N3.frac (489865819420120771387) (894072925106250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (894072925106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894072925106249999999 rfl
  have hInt12 : (1 : Int) * 894072925106250000000 ≤ (489865819420120771387 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3024853630254716171096 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (894072925106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894072925106249999999 rfl
  have hInt24 : (3 : Int) * 894072925106250000000 ≤ (489865819420120771387 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1236707780042216171096 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G037082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (894072925106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894072925106249999999 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (489865819420120771387 : Int) * 8 < (5 : Int) * 894072925106250000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551438070170283828903 rfl
  have hBridge37 : q11EdgeS004G037082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G037082P07AtanIndex]
theorem q11EdgeS004G037082P07AtanRatio_exact : (q11EdgeS004G037082P07AtanReduced - (q11EdgeS004G037082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G037082P07AtanReduced * ((q11EdgeS004G037082P07AtanIndex : Rat) / 4)) = q11EdgeS004G037082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G037082P07AtanReduced = N3.frac (489865819420120771387) (894072925106250000000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G037082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G037082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G037082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G037082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (894072925106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (894072925106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((489865819420120771387 : Int) * 2 - (1 : Int) * 894072925106250000000) * (894072925106250000000 : Int) = (42829356866995771387 : Int) * 894072925106250000000 * 2 := rfl
  have hBridge16 : (q11EdgeS004G037082P07AtanReduced - ((q11EdgeS004G037082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (42829356866995771387) (894072925106250000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (894072925106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1788145850212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (489865819420120771387 : Int) * (1 : Int) * (1788145850212500000000 : Int) = (489865819420120771387 : Int) * 894072925106250000000 * 2 := rfl
  have hBridge22 : (q11EdgeS004G037082P07AtanReduced * ((q11EdgeS004G037082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (489865819420120771387) (1788145850212500000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1788145850212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1788145850212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1788145850212500000000 + (489865819420120771387 : Int) * 1) * (1788145850212500000000 : Int) = (2278011669632620771387 : Int) * 1 * 1788145850212500000000 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G037082P07AtanReduced * ((q11EdgeS004G037082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2278011669632620771387) (1788145850212500000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (894072925106250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1788145850212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2278011669632620771387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2278011669632620771387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (42829356866995771387 : Int) * 1788145850212500000000 * (2278011669632620771387 : Int) = (85658713733991542774 : Int) * 894072925106250000000 * (2278011669632620771387 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P07AtanReduced - ((q11EdgeS004G037082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P07AtanReduced * ((q11EdgeS004G037082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (85658713733991542774) (2278011669632620771387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G037082P07AtanRatio = N3.frac (85658713733991542774) (2278011669632620771387) := rfl
  have hInt35 : (2278011669632620771387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2278011669632620771387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (85658713733991542774 : Int) * 2278011669632620771387 = (85658713733991542774 : Int) * 2278011669632620771387 := rfl
  have hBridge38 : ((q11EdgeS004G037082P07AtanReduced - ((q11EdgeS004G037082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G037082P07AtanReduced * ((q11EdgeS004G037082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G037082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G037082P07AtanDown_exact : rdn q11EdgeS004G037082P07AtanRatio = q11EdgeS004G037082P07AtanDown := by
  have hBridge1 : q11EdgeS004G037082P07AtanRatio = N3.frac (85658713733991542774) (2278011669632620771387) := rfl
  have hInt2 : 0 < (2278011669632620771387 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41344279762 : Int) * 2278011669632620771387 ≤ (85658713733991542774 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 467655323781897720730 rfl
  have hInt4 : (85658713733991542774 : Int) * 1099511627776 < ((41344279762 : Int)+1) * 2278011669632620771387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1810356345850723050656 rfl
  have hBridge5 : (rdn q11EdgeS004G037082P07AtanRatio) = N3.frac (41344279762) 1099511627776 := root129_rdn_cert (41344279762 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41344279762 : Int) * 549755813888 = (20672139881 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G037082P07AtanRatio) = q11EdgeS004G037082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G037082P07AtanUp_exact : rup q11EdgeS004G037082P07AtanRatio = q11EdgeS004G037082P07AtanUp := by
  have hBridge1 : q11EdgeS004G037082P07AtanRatio = N3.frac (85658713733991542774) (2278011669632620771387) := rfl
  have hInt2 : 0 < (2278011669632620771387 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41344279763 : Int)-1) * 2278011669632620771387 < (85658713733991542774 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 467655323781897720729 rfl
  have hInt4 : (85658713733991542774 : Int) * 1099511627776 ≤ (41344279763 : Int) * 2278011669632620771387 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1810356345850723050657 rfl
  have hBridge5 : (rup q11EdgeS004G037082P07AtanRatio) = N3.frac (41344279763) 1099511627776 := root129_rup_cert (41344279763 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G037082P07AtanUp = N3.frac (41344279763) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41344279763 : Int) * 1099511627776 = (41344279763 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G037082P07AtanRatio) = q11EdgeS004G037082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G037082P07AtanH0 : Rat := ((8733674145787441360039989724904632437234702450754086372241404453500322574434607697677523762737102735694334819474296554837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G037082P07AtanH1 : Rat := ((9628805342684709947089253667563397676495792599636585714652840830980718516327544759041058742568443 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G037082P07AtanH2 : Rat := ((19112339950420105967569380336520071479447442405382951311715398969174049717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G037082P07AtanH3 : Rat := ((9033107966713564152519994348155009667954104338719 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G037082P07AtanH4 : Rat := ((3320699967634893554194535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G037082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G037082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G037082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G037082P07AtanP1 : Rat := ((427337367259630694161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G037082P07AtanP2 : Rat := ((182617225456392483537696125524522719493921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G037082P07AtanP3 : Rat := ((78039164342793174244588928063505842960823796536429195849695281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G037082P07AtanP4 : Rat := ((33349051033390882917318597702786245911216840862019509959496648777548533026355954241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G037082P07AtanP5 : Rat := ((14251295669216326257102097563913027181883413529765904057921169525030526734463632791621453954866381886801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G037082P07AtanP6 : Rat := ((6090111171321481603415263248145375799673374349445589824591988984774985883729431315210633297482816827364088886239660553668961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G037082P07AtanH6_exact : hsum (-q11EdgeS004G037082P07AtanDown ^ 2) 6 0 = q11EdgeS004G037082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20672139881 : Int) * (20672139881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07AtanDown ^ 2) = (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) := pow_two q11EdgeS004G037082P07AtanDown
  have hBridge8 : (q11EdgeS004G037082P07AtanDown ^ 2) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P07AtanDown ^ 2)) = N3.frac (-427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G037082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G037082P07AtanH5_exact : hsum (-q11EdgeS004G037082P07AtanDown ^ 2) 5 1 = q11EdgeS004G037082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20672139881 : Int) * (20672139881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07AtanDown ^ 2) = (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) := pow_two q11EdgeS004G037082P07AtanDown
  have hBridge8 : (q11EdgeS004G037082P07AtanDown ^ 2) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P07AtanDown ^ 2)) = N3.frac (-427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-427337367259630694161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH6)) = q11EdgeS004G037082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P07AtanDown ^ 2) 5 0 q11EdgeS004G037082P07AtanH6 q11EdgeS004G037082P07AtanH5 q11EdgeS004G037082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_58ac78c0eff7afbc : q11EdgeS004G037082P07AtanH4 = N3.frac (3320699967634893554194535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanH4_exact : hsum (-q11EdgeS004G037082P07AtanDown ^ 2) 4 2 = q11EdgeS004G037082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20672139881 : Int) * (20672139881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07AtanDown ^ 2) = (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) := pow_two q11EdgeS004G037082P07AtanDown
  have hBridge8 : (q11EdgeS004G037082P07AtanDown ^ 2) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P07AtanDown ^ 2)) = N3.frac (-427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P07AtanH4 = N3.frac (3320699967634893554194535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58ac78c0eff7afbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-427337367259630694161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-427337367259630694161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH5) = N3.frac (-427337367259630694161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-427337367259630694161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320699967634893554194535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH5)) = N3.frac (3320699967634893554194535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320699967634893554194535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320699967634893554194535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH5)) = q11EdgeS004G037082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P07AtanDown ^ 2) 4 1 q11EdgeS004G037082P07AtanH5 q11EdgeS004G037082P07AtanH4 q11EdgeS004G037082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1b28a86223426c03 : q11EdgeS004G037082P07AtanH3 = N3.frac (9033107966713564152519994348155009667954104338719) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanH3_exact : hsum (-q11EdgeS004G037082P07AtanDown ^ 2) 3 3 = q11EdgeS004G037082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20672139881 : Int) * (20672139881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07AtanDown ^ 2) = (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) := pow_two q11EdgeS004G037082P07AtanDown
  have hBridge8 : (q11EdgeS004G037082P07AtanDown ^ 2) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P07AtanDown ^ 2)) = N3.frac (-427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P07AtanH3 = N3.frac (9033107966713564152519994348155009667954104338719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1b28a86223426c03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P07AtanH4 = N3.frac (3320699967634893554194535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_58ac78c0eff7afbc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-427337367259630694161 : Int) * (3320699967634893554194535 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1419059181628236266472222039570216595282610135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH4) = N3.frac (-1419059181628236266472222039570216595282610135) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1419059181628236266472222039570216595282610135 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9033107966713564152519994348155009667954104338719 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH4)) = N3.frac (9033107966713564152519994348155009667954104338719) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9033107966713564152519994348155009667954104338719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9033107966713564152519994348155009667954104338719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH4)) = q11EdgeS004G037082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P07AtanDown ^ 2) 3 2 q11EdgeS004G037082P07AtanH4 q11EdgeS004G037082P07AtanH3 q11EdgeS004G037082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_93b79eefc4a74955 : q11EdgeS004G037082P07AtanH2 = N3.frac (19112339950420105967569380336520071479447442405382951311715398969174049717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanH2_exact : hsum (-q11EdgeS004G037082P07AtanDown ^ 2) 2 4 = q11EdgeS004G037082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20672139881 : Int) * (20672139881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07AtanDown ^ 2) = (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) := pow_two q11EdgeS004G037082P07AtanDown
  have hBridge8 : (q11EdgeS004G037082P07AtanDown ^ 2) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P07AtanDown ^ 2)) = N3.frac (-427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P07AtanH2 = N3.frac (19112339950420105967569380336520071479447442405382951311715398969174049717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_93b79eefc4a74955
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P07AtanH3 = N3.frac (9033107966713564152519994348155009667954104338719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_1b28a86223426c03
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-427337367259630694161 : Int) * (9033107966713564152519994348155009667954104338719 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3860184576667370239952582742368614949406333094672043839023635839519759 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH3) = N3.frac (-3860184576667370239952582742368614949406333094672043839023635839519759) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3860184576667370239952582742368614949406333094672043839023635839519759 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19112339950420105967569380336520071479447442405382951311715398969174049717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH3)) = N3.frac (19112339950420105967569380336520071479447442405382951311715398969174049717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19112339950420105967569380336520071479447442405382951311715398969174049717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19112339950420105967569380336520071479447442405382951311715398969174049717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH3)) = q11EdgeS004G037082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P07AtanDown ^ 2) 2 3 q11EdgeS004G037082P07AtanH3 q11EdgeS004G037082P07AtanH2 q11EdgeS004G037082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_221d306cb2acfbd5 : q11EdgeS004G037082P07AtanH1 = N3.frac (9628805342684709947089253667563397676495792599636585714652840830980718516327544759041058742568443) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanH1_exact : hsum (-q11EdgeS004G037082P07AtanDown ^ 2) 1 5 = q11EdgeS004G037082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20672139881 : Int) * (20672139881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07AtanDown ^ 2) = (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) := pow_two q11EdgeS004G037082P07AtanDown
  have hBridge8 : (q11EdgeS004G037082P07AtanDown ^ 2) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P07AtanDown ^ 2)) = N3.frac (-427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P07AtanH1 = N3.frac (9628805342684709947089253667563397676495792599636585714652840830980718516327544759041058742568443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_221d306cb2acfbd5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P07AtanH2 = N3.frac (19112339950420105967569380336520071479447442405382951311715398969174049717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_93b79eefc4a74955
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-427337367259630694161 : Int) * (19112339950420105967569380336520071479447442405382951311715398969174049717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-8167417036583588716410670818761278059378194589718774756663298060936887096829597507852235602437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH2) = N3.frac (-8167417036583588716410670818761278059378194589718774756663298060936887096829597507852235602437) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-8167417036583588716410670818761278059378194589718774756663298060936887096829597507852235602437 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9628805342684709947089253667563397676495792599636585714652840830980718516327544759041058742568443 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH2)) = N3.frac (9628805342684709947089253667563397676495792599636585714652840830980718516327544759041058742568443) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9628805342684709947089253667563397676495792599636585714652840830980718516327544759041058742568443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9628805342684709947089253667563397676495792599636585714652840830980718516327544759041058742568443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH2)) = q11EdgeS004G037082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P07AtanDown ^ 2) 1 4 q11EdgeS004G037082P07AtanH2 q11EdgeS004G037082P07AtanH1 q11EdgeS004G037082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8c58ef9059ff6fe6 : q11EdgeS004G037082P07AtanH0 = N3.frac (8733674145787441360039989724904632437234702450754086372241404453500322574434607697677523762737102735694334819474296554837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanH0_exact : hsum (-q11EdgeS004G037082P07AtanDown ^ 2) 0 6 = q11EdgeS004G037082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20672139881 : Int) * (20672139881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G037082P07AtanDown ^ 2) = (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) := pow_two q11EdgeS004G037082P07AtanDown
  have hBridge8 : (q11EdgeS004G037082P07AtanDown ^ 2) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G037082P07AtanDown ^ 2)) = N3.frac (-427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G037082P07AtanH0 = N3.frac (8733674145787441360039989724904632437234702450754086372241404453500322574434607697677523762737102735694334819474296554837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c58ef9059ff6fe6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G037082P07AtanH1 = N3.frac (9628805342684709947089253667563397676495792599636585714652840830980718516327544759041058742568443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_221d306cb2acfbd5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-427337367259630694161 : Int) * (9628805342684709947089253667563397676495792599636585714652840830980718516327544759041058742568443 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4114748324998350075010207703215360179780529864331080842809091825208685612613727509703921946176156810943003656142961323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH1) = N3.frac (-4114748324998350075010207703215360179780529864331080842809091825208685612613727509703921946176156810943003656142961323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4114748324998350075010207703215360179780529864331080842809091825208685612613727509703921946176156810943003656142961323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733674145787441360039989724904632437234702450754086372241404453500322574434607697677523762737102735694334819474296554837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH1)) = N3.frac (8733674145787441360039989724904632437234702450754086372241404453500322574434607697677523762737102735694334819474296554837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733674145787441360039989724904632437234702450754086372241404453500322574434607697677523762737102735694334819474296554837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733674145787441360039989724904632437234702450754086372241404453500322574434607697677523762737102735694334819474296554837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G037082P07AtanDown ^ 2)) * q11EdgeS004G037082P07AtanH1)) = q11EdgeS004G037082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G037082P07AtanDown ^ 2) 0 5 q11EdgeS004G037082P07AtanH1 q11EdgeS004G037082P07AtanH0 q11EdgeS004G037082P07AtanH1_exact hBridge33
theorem q11EdgeS004G037082P07AtanP0_exact : (q11EdgeS004G037082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G037082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G037082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G037082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b43da5f7c08537ee : q11EdgeS004G037082P07AtanP1 = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanP1_exact : (q11EdgeS004G037082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G037082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G037082P07AtanP1 = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b43da5f7c08537ee
  have hBridge2 : q11EdgeS004G037082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20672139881 : Int) * (20672139881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P07AtanDown ^ 2) = (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) := pow_two q11EdgeS004G037082P07AtanDown
  have hBridge10 : (q11EdgeS004G037082P07AtanDown ^ 2) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (427337367259630694161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P07AtanP0 * (q11EdgeS004G037082P07AtanDown ^ 2)) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (427337367259630694161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (427337367259630694161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P07AtanP0 * (q11EdgeS004G037082P07AtanDown ^ 2)) = q11EdgeS004G037082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P07AtanDown ^ 2) 0 q11EdgeS004G037082P07AtanP0 q11EdgeS004G037082P07AtanP1 q11EdgeS004G037082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fa7f0d7aca8e14fc : q11EdgeS004G037082P07AtanP2 = N3.frac (182617225456392483537696125524522719493921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanP2_exact : (q11EdgeS004G037082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G037082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G037082P07AtanP2 = N3.frac (182617225456392483537696125524522719493921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fa7f0d7aca8e14fc
  have hBridge2 : q11EdgeS004G037082P07AtanP1 = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b43da5f7c08537ee
  have hBridge3 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20672139881 : Int) * (20672139881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P07AtanDown ^ 2) = (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) := pow_two q11EdgeS004G037082P07AtanDown
  have hBridge10 : (q11EdgeS004G037082P07AtanDown ^ 2) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (427337367259630694161 : Int) * (427337367259630694161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (182617225456392483537696125524522719493921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P07AtanP1 * (q11EdgeS004G037082P07AtanDown ^ 2)) = N3.frac (182617225456392483537696125524522719493921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182617225456392483537696125524522719493921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (182617225456392483537696125524522719493921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P07AtanP1 * (q11EdgeS004G037082P07AtanDown ^ 2)) = q11EdgeS004G037082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P07AtanDown ^ 2) 1 q11EdgeS004G037082P07AtanP1 q11EdgeS004G037082P07AtanP2 q11EdgeS004G037082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a64cdfa052bb11bc : q11EdgeS004G037082P07AtanP3 = N3.frac (78039164342793174244588928063505842960823796536429195849695281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanP3_exact : (q11EdgeS004G037082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G037082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G037082P07AtanP3 = N3.frac (78039164342793174244588928063505842960823796536429195849695281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a64cdfa052bb11bc
  have hBridge2 : q11EdgeS004G037082P07AtanP2 = N3.frac (182617225456392483537696125524522719493921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fa7f0d7aca8e14fc
  have hBridge3 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20672139881 : Int) * (20672139881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P07AtanDown ^ 2) = (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) := pow_two q11EdgeS004G037082P07AtanDown
  have hBridge10 : (q11EdgeS004G037082P07AtanDown ^ 2) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182617225456392483537696125524522719493921 : Int) * (427337367259630694161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (78039164342793174244588928063505842960823796536429195849695281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P07AtanP2 * (q11EdgeS004G037082P07AtanDown ^ 2)) = N3.frac (78039164342793174244588928063505842960823796536429195849695281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78039164342793174244588928063505842960823796536429195849695281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (78039164342793174244588928063505842960823796536429195849695281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P07AtanP2 * (q11EdgeS004G037082P07AtanDown ^ 2)) = q11EdgeS004G037082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P07AtanDown ^ 2) 2 q11EdgeS004G037082P07AtanP2 q11EdgeS004G037082P07AtanP3 q11EdgeS004G037082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_753249d65af8e9c7 : q11EdgeS004G037082P07AtanP4 = N3.frac (33349051033390882917318597702786245911216840862019509959496648777548533026355954241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanP4_exact : (q11EdgeS004G037082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G037082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G037082P07AtanP4 = N3.frac (33349051033390882917318597702786245911216840862019509959496648777548533026355954241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_753249d65af8e9c7
  have hBridge2 : q11EdgeS004G037082P07AtanP3 = N3.frac (78039164342793174244588928063505842960823796536429195849695281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a64cdfa052bb11bc
  have hBridge3 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20672139881 : Int) * (20672139881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P07AtanDown ^ 2) = (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) := pow_two q11EdgeS004G037082P07AtanDown
  have hBridge10 : (q11EdgeS004G037082P07AtanDown ^ 2) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78039164342793174244588928063505842960823796536429195849695281 : Int) * (427337367259630694161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (33349051033390882917318597702786245911216840862019509959496648777548533026355954241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P07AtanP3 * (q11EdgeS004G037082P07AtanDown ^ 2)) = N3.frac (33349051033390882917318597702786245911216840862019509959496648777548533026355954241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33349051033390882917318597702786245911216840862019509959496648777548533026355954241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (33349051033390882917318597702786245911216840862019509959496648777548533026355954241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P07AtanP3 * (q11EdgeS004G037082P07AtanDown ^ 2)) = q11EdgeS004G037082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P07AtanDown ^ 2) 3 q11EdgeS004G037082P07AtanP3 q11EdgeS004G037082P07AtanP4 q11EdgeS004G037082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b706f4aa38bff5b9 : q11EdgeS004G037082P07AtanP5 = N3.frac (14251295669216326257102097563913027181883413529765904057921169525030526734463632791621453954866381886801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanP5_exact : (q11EdgeS004G037082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G037082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G037082P07AtanP5 = N3.frac (14251295669216326257102097563913027181883413529765904057921169525030526734463632791621453954866381886801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b706f4aa38bff5b9
  have hBridge2 : q11EdgeS004G037082P07AtanP4 = N3.frac (33349051033390882917318597702786245911216840862019509959496648777548533026355954241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_753249d65af8e9c7
  have hBridge3 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20672139881 : Int) * (20672139881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P07AtanDown ^ 2) = (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) := pow_two q11EdgeS004G037082P07AtanDown
  have hBridge10 : (q11EdgeS004G037082P07AtanDown ^ 2) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33349051033390882917318597702786245911216840862019509959496648777548533026355954241 : Int) * (427337367259630694161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (14251295669216326257102097563913027181883413529765904057921169525030526734463632791621453954866381886801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P07AtanP4 * (q11EdgeS004G037082P07AtanDown ^ 2)) = N3.frac (14251295669216326257102097563913027181883413529765904057921169525030526734463632791621453954866381886801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14251295669216326257102097563913027181883413529765904057921169525030526734463632791621453954866381886801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (14251295669216326257102097563913027181883413529765904057921169525030526734463632791621453954866381886801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P07AtanP4 * (q11EdgeS004G037082P07AtanDown ^ 2)) = q11EdgeS004G037082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P07AtanDown ^ 2) 4 q11EdgeS004G037082P07AtanP4 q11EdgeS004G037082P07AtanP5 q11EdgeS004G037082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7460a343103a3d89 : q11EdgeS004G037082P07AtanP6 = N3.frac (6090111171321481603415263248145375799673374349445589824591988984774985883729431315210633297482816827364088886239660553668961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanP6_exact : (q11EdgeS004G037082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G037082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G037082P07AtanP6 = N3.frac (6090111171321481603415263248145375799673374349445589824591988984774985883729431315210633297482816827364088886239660553668961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7460a343103a3d89
  have hBridge2 : q11EdgeS004G037082P07AtanP5 = N3.frac (14251295669216326257102097563913027181883413529765904057921169525030526734463632791621453954866381886801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b706f4aa38bff5b9
  have hBridge3 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20672139881 : Int) * (20672139881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (427337367259630694161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G037082P07AtanDown ^ 2) = (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanDown) := pow_two q11EdgeS004G037082P07AtanDown
  have hBridge10 : (q11EdgeS004G037082P07AtanDown ^ 2) = N3.frac (427337367259630694161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14251295669216326257102097563913027181883413529765904057921169525030526734463632791621453954866381886801 : Int) * (427337367259630694161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (6090111171321481603415263248145375799673374349445589824591988984774985883729431315210633297482816827364088886239660553668961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G037082P07AtanP5 * (q11EdgeS004G037082P07AtanDown ^ 2)) = N3.frac (6090111171321481603415263248145375799673374349445589824591988984774985883729431315210633297482816827364088886239660553668961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6090111171321481603415263248145375799673374349445589824591988984774985883729431315210633297482816827364088886239660553668961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (6090111171321481603415263248145375799673374349445589824591988984774985883729431315210633297482816827364088886239660553668961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G037082P07AtanP5 * (q11EdgeS004G037082P07AtanDown ^ 2)) = q11EdgeS004G037082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G037082P07AtanDown ^ 2) 5 q11EdgeS004G037082P07AtanP5 q11EdgeS004G037082P07AtanP6 q11EdgeS004G037082P07AtanP5_exact hBridge19
def q11EdgeS004G037082P07AtanSeries : QI := ⟨((709357938701634783822607974033961945544762027066975158205671454128001492127491860638005440740138349321702569361755587543662323436079641299846968766207665519 : Rat) / (45045 * 2 ^ 507)), ((709357938718800209920770728929042048394899582030228451683520347733708868956097217806180435644833937930951192922576015051915395524277594833142149091403979409 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G037082P07AtanShifted : QI := ⟨((902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G037082P07AtanPositive : QI := ⟨((902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G037082P07AtanValue : QI := ⟨((551110747443 : Rat) / 1099511627776), ((551110747445 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7e9a59f03c0ccc36 : q11EdgeS004G037082P07AtanSeries.lo = N3.frac (709357938701634783822607974033961945544762027066975158205671454128001492127491860638005440740138349321702569361755587543662323436079641299846968766207665519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_64d201753ef37153 : q11EdgeS004G037082P07AtanSeries.hi = N3.frac (709357938718800209920770728929042048394899582030228451683520347733708868956097217806180435644833937930951192922576015051915395524277594833142149091403979409) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanSeries_exact : atser q11EdgeS004G037082P07AtanRatio = q11EdgeS004G037082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G037082P07AtanRatio q11EdgeS004G037082P07AtanDown q11EdgeS004G037082P07AtanUp q11EdgeS004G037082P07AtanH0 q11EdgeS004G037082P07AtanP6 q11EdgeS004G037082P07AtanSeries
    q11EdgeS004G037082P07AtanDown_exact q11EdgeS004G037082P07AtanUp_exact q11EdgeS004G037082P07AtanH0_exact q11EdgeS004G037082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P07AtanDown = N3.frac (20672139881) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G037082P07AtanUp = N3.frac (41344279763) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G037082P07AtanH0 = N3.frac (8733674145787441360039989724904632437234702450754086372241404453500322574434607697677523762737102735694334819474296554837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c58ef9059ff6fe6
  have hBridge7 : q11EdgeS004G037082P07AtanP6 = N3.frac (6090111171321481603415263248145375799673374349445589824591988984774985883729431315210633297482816827364088886239660553668961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7460a343103a3d89
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (20672139881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20672139881 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G037082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20672139881 : Int) * (8733674145787441360039989724904632437234702450754086372241404453500322574434607697677523762737102735694334819474296554837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (180543733616791174687831551347031271127405721889401987419330148362655028337334244813749130053002843180941061047421541265666851154397 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanH0) = N3.frac (180543733616791174687831551347031271127405721889401987419330148362655028337334244813749130053002843180941061047421541265666851154397) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20672139881 : Int) * (6090111171321481603415263248145375799673374349445589824591988984774985883729431315210633297482816827364088886239660553668961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (125895630024398423325968489196099622354160228663016607652515850045279687498255206104616014504161074649171073972463759055402669559933641 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanP6) = N3.frac (125895630024398423325968489196099622354160228663016607652515850045279687498255206104616014504161074649171073972463759055402669559933641) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (125895630024398423325968489196099622354160228663016607652515850045279687498255206104616014504161074649171073972463759055402669559933641 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (125895630024398423325968489196099622354160228663016607652515850045279687498255206104616014504161074649171073972463759055402669559933641 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanP6) / (13 : Rat)) = N3.frac (125895630024398423325968489196099622354160228663016607652515850045279687498255206104616014504161074649171073972463759055402669559933641) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((180543733616791174687831551347031271127405721889401987419330148362655028337334244813749130053002843180941061047421541265666851154397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (125895630024398423325968489196099622354160228663016607652515850045279687498255206104616014504161074649171073972463759055402669559933641 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (709357938701634783822607974033961945544762027066975158205671454128001492127491860638005440740138349321702569361755587543662323436079641299846968766207665519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanH0) - ((q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanP6) / (13 : Rat))) = N3.frac (709357938701634783822607974033961945544762027066975158205671454128001492127491860638005440740138349321702569361755587543662323436079641299846968766207665519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((180543733616791174687831551347031271127405721889401987419330148362655028337334244813749130053002843180941061047421541265666851154397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (125895630024398423325968489196099622354160228663016607652515850045279687498255206104616014504161074649171073972463759055402669559933641 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (709357938701634784695064690103043019193723657195945541120001838762706583159426701451793675103046927626691549875591834862417866065253491553787468816547797649 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanH0) + ((q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanP6) / (13 : Rat))) = N3.frac (709357938701634784695064690103043019193723657195945541120001838762706583159426701451793675103046927626691549875591834862417866065253491553787468816547797649) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41344279763 : Int) * 549755813888 - (20672139881 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G037082P07AtanUp - q11EdgeS004G037082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((709357938701634784695064690103043019193723657195945541120001838762706583159426701451793675103046927626691549875591834862417866065253491553787468816547797649 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (709357938718800209920770728929042048394899582030228451683520347733708868956097217806180435644833937930951192922576015051915395524277594833142149091403979409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanH0) + ((q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P07AtanUp - q11EdgeS004G037082P07AtanDown)) = N3.frac (709357938718800209920770728929042048394899582030228451683520347733708868956097217806180435644833937930951192922576015051915395524277594833142149091403979409) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G037082P07AtanSeries.lo = N3.frac (709357938701634783822607974033961945544762027066975158205671454128001492127491860638005440740138349321702569361755587543662323436079641299846968766207665519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e9a59f03c0ccc36
  have hBridge52 : q11EdgeS004G037082P07AtanSeries.hi = N3.frac (709357938718800209920770728929042048394899582030228451683520347733708868956097217806180435644833937930951192922576015051915395524277594833142149091403979409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64d201753ef37153
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (709357938701634783822607974033961945544762027066975158205671454128001492127491860638005440740138349321702569361755587543662323436079641299846968766207665519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (709357938701634783822607974033961945544762027066975158205671454128001492127491860638005440740138349321702569361755587543662323436079641299846968766207665519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanH0) - ((q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanP6) / (13 : Rat))) = q11EdgeS004G037082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (709357938718800209920770728929042048394899582030228451683520347733708868956097217806180435644833937930951192922576015051915395524277594833142149091403979409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (709357938718800209920770728929042048394899582030228451683520347733708868956097217806180435644833937930951192922576015051915395524277594833142149091403979409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanH0) + ((q11EdgeS004G037082P07AtanDown * q11EdgeS004G037082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G037082P07AtanUp - q11EdgeS004G037082P07AtanDown)) = q11EdgeS004G037082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3f9b34a2986b30f0 : q11EdgeS004G037082P07AtanShifted.lo = N3.frac (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28c9b10a2fba9e3d : q11EdgeS004G037082P07AtanShifted.hi = N3.frac (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanShifted_exact : atanS q11EdgeS004G037082P07AtanReduced = q11EdgeS004G037082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G037082P07AtanReduced q11EdgeS004G037082P07AtanRatio q11EdgeS004G037082P07AtanIndex q11EdgeS004G037082P07AtanSeries q11EdgeS004G037082P07AtanShifted
    q11EdgeS004G037082P07AtanIndex_exact q11EdgeS004G037082P07AtanRatio_exact q11EdgeS004G037082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G037082P07AtanSeries.lo = N3.frac (709357938701634783822607974033961945544762027066975158205671454128001492127491860638005440740138349321702569361755587543662323436079641299846968766207665519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7e9a59f03c0ccc36
  have hBridge9 : q11EdgeS004G037082P07AtanSeries.hi = N3.frac (709357938718800209920770728929042048394899582030228451683520347733708868956097217806180435644833937930951192922576015051915395524277594833142149091403979409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_64d201753ef37153
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (709357938701634783822607974033961945544762027066975158205671454128001492127491860638005440740138349321702569361755587543662323436079641299846968766207665519 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G037082P07AtanSeries.lo) = N3.frac (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (709357938718800209920770728929042048394899582030228451683520347733708868956097217806180435644833937930951192922576015051915395524277594833142149091403979409 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G037082P07AtanSeries.hi) = N3.frac (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G037082P07AtanShifted.lo = N3.frac (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f9b34a2986b30f0
  have hBridge21 : q11EdgeS004G037082P07AtanShifted.hi = N3.frac (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28c9b10a2fba9e3d
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G037082P07AtanSeries.lo) = q11EdgeS004G037082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G037082P07AtanSeries.hi) = q11EdgeS004G037082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G037082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_895de550e2040d8f : q11EdgeS004G037082P07AtanPositive.lo = N3.frac (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f86cd7d293475bb : q11EdgeS004G037082P07AtanPositive.hi = N3.frac (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G037082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G037082P07AtanPositive_exact : atanP q11EdgeS004G037082P07AtanMagnitude = q11EdgeS004G037082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G037082P07AtanMagnitude q11EdgeS004G037082P07AtanReduced q11EdgeS004G037082P07AtanShifted q11EdgeS004G037082P07AtanPositive
    q11EdgeS004G037082P07AtanReduced_exact q11EdgeS004G037082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P07AtanMagnitude = N3.frac (489865819420120771387) (894072925106250000000) := rfl
  have hInt5 : 0 < (894072925106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894072925106249999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (489865819420120771387 : Int) * 1 ≤ (1 : Int) * 894072925106250000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 404207105686129228613 rfl
  have hBridge8 : q11EdgeS004G037082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P07AtanShifted.lo = N3.frac (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f9b34a2986b30f0
  have hBridge10 : q11EdgeS004G037082P07AtanShifted.hi = N3.frac (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_28c9b10a2fba9e3d
  have hBridge11 : q11EdgeS004G037082P07AtanPositive.lo = N3.frac (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_895de550e2040d8f
  have hBridge12 : q11EdgeS004G037082P07AtanPositive.hi = N3.frac (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f86cd7d293475bb
  have hInt13 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G037082P07AtanShifted.lo = q11EdgeS004G037082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt19 : (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G037082P07AtanShifted.hi = q11EdgeS004G037082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G037082P07AtanValue_exact : atanI q11EdgeS004G037082P07AtanArgument = q11EdgeS004G037082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G037082P07AtanArgument q11EdgeS004G037082P07AtanMagnitude q11EdgeS004G037082P07AtanPositive q11EdgeS004G037082P07AtanValue
    q11EdgeS004G037082P07AtanMagnitude_exact q11EdgeS004G037082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P07AtanArgument = N3.frac (489865819420120771387) (894072925106250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (894072925106250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894072925106249999999 rfl
  have hInt7 : (0 : Int) * 894072925106250000000 ≤ (489865819420120771387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 489865819420120771387 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G037082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G037082P07AtanPositive.lo = N3.frac (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_895de550e2040d8f
  have hBridge10 : q11EdgeS004G037082P07AtanPositive.hi = N3.frac (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f86cd7d293475bb
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (551110747443 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 111298550493097892822510996167298093255781637774916153355842470129378384741695241736865595019002192497590529626846335543981360626490569191992451539639819473192404400472064 rfl
  have hInt13 : (902180702811893793152397949273148618219829127198283536257011955300630705591477874541124028572113653446819527334181588647041899233576247151808606206012210689195133290443839 : Int) * 1099511627776 < ((551110747443 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1688626741653895643978564808197926562647522084930282252921926813023579950940049940449620016660933754265857843011409809458584451398770753196767112977736180526807595599527935 rfl
  have hBridge14 : (rdn q11EdgeS004G037082P07AtanPositive.lo) = N3.frac (551110747443) 1099511627776 := root129_rdn_cert (551110747443 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((551110747445 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 22259728791170806310303959586671867646576629814555371407121650676620046115851655704866320689304637862447125444656464271053702923177554189400040437153432188236276399341567 rfl
  have hInt17 : (180436140562706163150839322282731518111864858100896979612504180909390298185960990466213715613231282572504705693588588097247952152319674370248144062520082786754339606148493 : Int) * 1099511627776 ≤ (551110747445 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 337725329638227901049911201286373063534084114726484309848432205953971621020497380732430801646682551490242549082994764729459459481874710288351872466321767811763723600658432 rfl
  have hBridge18 : (rup q11EdgeS004G037082P07AtanPositive.hi) = N3.frac (551110747445) 1099511627776 := root129_rup_cert (551110747445 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G037082P07AtanValue.lo = N3.frac (551110747443) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G037082P07AtanValue.hi = N3.frac (551110747445) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (551110747443 : Int) * 1099511627776 = (551110747443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G037082P07AtanPositive.lo) = q11EdgeS004G037082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (551110747445 : Int) * 1099511627776 = (551110747445 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G037082P07AtanPositive.hi) = q11EdgeS004G037082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G037082P07 : EV := ⟨⟨((23136316883 : Rat) / 549755813888), ((11568158535 : Rat) / 274877906944)⟩, ⟨((43933366801 : Rat) / 274877906944), ((351466935727 : Rat) / 2199023255552)⟩, ⟨((551110747443 : Rat) / 1099511627776), ((551110747445 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G037082P07AtU_exact : edge q11EdgeS004G037082P07U q11EdgeS004G037082Y = q11EdgeS004G037082P07 := by
  refine q11Edge082_exact q11EdgeS004G037082P07U q11EdgeS004G037082Y q11EdgeS004G037082P07LogArgument q11EdgeS004G037082P07AtanArgument q11EdgeS004G037082P07LogValue q11EdgeS004G037082P07AtanValue q11EdgeS004G037082P07
    q11EdgeS004G037082P07LogArgument_exact q11EdgeS004G037082P07AtanArgument_exact q11EdgeS004G037082P07LogValue_exact q11EdgeS004G037082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G037082P07U = N3.frac (489865819420120771387) (868890511747082205625) := rfl
  have hBridge5 : q11EdgeS004G037082Y = N3.frac (1430516680170000000) (1390224818795331529) := rfl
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
  have hInt17 : 0 < (868890511747082205625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 868890511747082205624 rfl
  have hInt18 : (0 : Int) * 868890511747082205625 ≤ (489865819420120771387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 489865819420120771387 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G037082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1390224818795331529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1390224818795331528 rfl
  have hInt22 : (0 : Int) * 1390224818795331529 ≤ (1430516680170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1430516680170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G037082P07LogValue.lo = N3.frac (43933366801) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G037082P07LogValue.hi = N3.frac (351466935727) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (43933366801 : Int) * (274877906944 : Int) = (43933366801 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.lo) = N3.frac (43933366801) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (351466935727 : Int) * (2199023255552 : Int) = (351466935727 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.hi) = N3.frac (351466935727) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G037082P07AtanValue.lo = N3.frac (551110747443) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G037082P07AtanValue.hi = N3.frac (551110747445) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((43933366801 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-230944540143 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.lo) - (1 : Rat)) = N3.frac (-230944540143) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (868890511747082205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (238838805232539001381307023360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (489865819420120771387 : Int) * (-230944540143 : Int) * (238838805232539001381307023360000 : Int) = (-113131836397753670469493147288341 : Int) * 868890511747082205625 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.lo) - (1 : Rat))) = N3.frac (-113131836397753670469493147288341) (238838805232539001381307023360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1430516680170000000 : Int) * (551110747443 : Int) * (11941940261626950069065351168 : Int) = (6159164975298184971135234375 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G037082Y * q11EdgeS004G037082P07AtanValue.lo) = N3.frac (6159164975298184971135234375) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (238838805232539001381307023360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (238838805232539001381307023360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-113131836397753670469493147288341 : Int) * 11941940261626950069065351168 + (6159164975298184971135234375 : Int) * 238838805232539001381307023360000) * (238838805232539001381307023360000 : Int) = (10051463108210028953211540211659 : Int) * 238838805232539001381307023360000 * 11941940261626950069065351168 := rfl
  have hBridge57 : ((q11EdgeS004G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P07AtanValue.lo)) = N3.frac (10051463108210028953211540211659) (238838805232539001381307023360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((351466935727 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1847556319825 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1847556319825) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (868890511747082205625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (76428417674412480442018247475200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (489865819420120771387 : Int) * (-1847556319825 : Int) * (76428417674412480442018247475200 : Int) = (-36202187621435853917632235233891 : Int) * 868890511747082205625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.hi) - (1 : Rat))) = N3.frac (-36202187621435853917632235233891) (76428417674412480442018247475200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1390224818795331529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1430516680170000000 : Int) * (551110747445 : Int) * (11941940261626950069065351168 : Int) = (6159164975320536794262890625 : Int) * 1390224818795331529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G037082Y * q11EdgeS004G037082P07AtanValue.hi) = N3.frac (6159164975320536794262890625) (11941940261626950069065351168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (76428417674412480442018247475200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (11941940261626950069065351168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (76428417674412480442018247475200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-36202187621435853917632235233891 : Int) * 11941940261626950069065351168 + (6159164975320536794262890625 : Int) * 76428417674412480442018247475200) * (76428417674412480442018247475200 : Int) = (3216468220615581565650264766109 : Int) * 76428417674412480442018247475200 * 11941940261626950069065351168 := rfl
  have hBridge77 : ((q11EdgeS004G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P07AtanValue.hi)) = N3.frac (3216468220615581565650264766109) (76428417674412480442018247475200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (238838805232539001381307023360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (46272633766 : Int) * 238838805232539001381307023360000 ≤ (10051463108210028953211540211659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4139686805121910648379889680384 rfl
  have hInt80 : (10051463108210028953211540211659 : Int) * 1099511627776 < ((46272633766 : Int)+1) * 238838805232539001381307023360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234699118427417090732927133679615 rfl
  have hBridge81 : (rdn ((q11EdgeS004G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P07AtanValue.lo))) = N3.frac (46272633766) 1099511627776 := root129_rdn_cert (46272633766 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (76428417674412480442018247475200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((46272634140 : Int)-1) * 76428417674412480442018247475200 < (3216468220615581565650264766109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68042438728017852727996431990783 rfl
  have hInt84 : (3216468220615581565650264766109 : Int) * 1099511627776 ≤ (46272634140 : Int) * 76428417674412480442018247475200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8385978946394627714021815484416 rfl
  have hBridge85 : (rup ((q11EdgeS004G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P07AtanValue.hi))) = N3.frac (46272634140) 1099511627776 := root129_rup_cert (46272634140 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G037082P07.g.lo = N3.frac (23136316883) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (46272633766 : Int) * 549755813888 = (23136316883 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P07AtanValue.lo))) = q11EdgeS004G037082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G037082P07.g.hi = N3.frac (11568158535) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (46272634140 : Int) * 274877906944 = (11568158535 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G037082Y * q11EdgeS004G037082P07AtanValue.hi))) = q11EdgeS004G037082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G037082P07.l.lo = N3.frac (43933366801) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (43933366801 : Int) * 274877906944 = (43933366801 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.lo) = q11EdgeS004G037082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G037082P07.l.hi = N3.frac (351466935727) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (351466935727 : Int) * 2199023255552 = (351466935727 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G037082P07LogValue.hi) = q11EdgeS004G037082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G037082P07.a.lo = N3.frac (551110747443) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (551110747443 : Int) * 1099511627776 = (551110747443 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G037082P07AtanValue.lo = q11EdgeS004G037082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G037082P07.a.hi = N3.frac (551110747445) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (551110747445 : Int) * 1099511627776 = (551110747445 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G037082P07AtanValue.hi = q11EdgeS004G037082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G037082P07_exact : edge (q11EdgeS004G037082X - pinnedEdge 7) q11EdgeS004G037082Y = q11EdgeS004G037082P07 := by
  rw [q11EdgeS004G037082P07U_exact]
  exact q11EdgeS004G037082P07AtU_exact

end Li2Lean.P0.Q11Data
end
