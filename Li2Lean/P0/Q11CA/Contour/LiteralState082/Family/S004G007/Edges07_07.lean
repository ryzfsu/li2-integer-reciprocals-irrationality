/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G007.Coordinates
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
def q11EdgeS004G007082P07U : Rat := ((29165809277072501027 : Rat) / 27249992725005880625)
def q11EdgeS004G007082P07LogArgument : Rat := ((1145624102016651829619805011356916054729 : Rat) / 742562103512873419601936940831750390625)
def q11EdgeS004G007082P07AtanArgument : Rat := ((29165809277072501027 : Rat) / 17174972233750000000)
theorem q11EdgeS004G007082P07U_exact : q11EdgeS004G007082X - pinnedEdge 7 = q11EdgeS004G007082P07U := by
  have hBridge1 : q11EdgeS004G007082X = N3.frac (478576408741632933841) (217999941800047045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (217999941800047045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27249992725005880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((478576408741632933841 : Int) * 32 - (36 : Int) * 217999941800047045000) * (27249992725005880625 : Int) = (29165809277072501027 : Int) * 217999941800047045000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G007082X - pinnedEdge 7) = N3.frac (29165809277072501027) (27249992725005880625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G007082P07U = N3.frac (29165809277072501027) (27249992725005880625) := rfl
  have hInt9 : (27249992725005880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (27249992725005880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29165809277072501027 : Int) * 27249992725005880625 = (29165809277072501027 : Int) * 27249992725005880625 := rfl
  have hBridge12 : (q11EdgeS004G007082X - pinnedEdge 7) = q11EdgeS004G007082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G007082P07LogArgument_exact : q11EdgeS004G007082P07U ^ 2 + q11EdgeS004G007082Y ^ 2 = q11EdgeS004G007082P07LogArgument := by
  have hBridge1 : q11EdgeS004G007082P07U = N3.frac (29165809277072501027) (27249992725005880625) := rfl
  have hInt2 : (27249992725005880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (27249992725005880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (742562103512873419601936940831750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29165809277072501027 : Int) * (29165809277072501027 : Int) * (742562103512873419601936940831750390625 : Int) = (850644430786568364980742511356916054729 : Int) * 27249992725005880625 * 27249992725005880625 := rfl
  have hBridge6 : (q11EdgeS004G007082P07U * q11EdgeS004G007082P07U) = N3.frac (850644430786568364980742511356916054729) (742562103512873419601936940831750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07U ^ 2) = (q11EdgeS004G007082P07U * q11EdgeS004G007082P07U) := pow_two q11EdgeS004G007082P07U
  have hBridge8 : (q11EdgeS004G007082P07U ^ 2) = N3.frac (850644430786568364980742511356916054729) (742562103512873419601936940831750390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt10 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1900958984992955954180958568529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27479955574000000 : Int) * (27479955574000000 : Int) * (1900958984992955954180958568529281 : Int) = (755147958349013669476000000000000 : Int) * 43599988360009409 * 43599988360009409 := rfl
  have hBridge14 : (q11EdgeS004G007082Y * q11EdgeS004G007082Y) = N3.frac (755147958349013669476000000000000) (1900958984992955954180958568529281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G007082Y ^ 2) = (q11EdgeS004G007082Y * q11EdgeS004G007082Y) := pow_two q11EdgeS004G007082Y
  have hBridge16 : (q11EdgeS004G007082Y ^ 2) = N3.frac (755147958349013669476000000000000) (1900958984992955954180958568529281) := hBridge15.trans hBridge14
  have hInt17 : (742562103512873419601936940831750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1900958984992955954180958568529281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (742562103512873419601936940831750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((850644430786568364980742511356916054729 : Int) * 1900958984992955954180958568529281 + (755147958349013669476000000000000 : Int) * 742562103512873419601936940831750390625) * (742562103512873419601936940831750390625 : Int) = (1145624102016651829619805011356916054729 : Int) * 742562103512873419601936940831750390625 * 1900958984992955954180958568529281 := rfl
  have hBridge21 : ((q11EdgeS004G007082P07U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = N3.frac (1145624102016651829619805011356916054729) (742562103512873419601936940831750390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G007082P07LogArgument = N3.frac (1145624102016651829619805011356916054729) (742562103512873419601936940831750390625) := rfl
  have hInt23 : (742562103512873419601936940831750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (742562103512873419601936940831750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1145624102016651829619805011356916054729 : Int) * 742562103512873419601936940831750390625 = (1145624102016651829619805011356916054729 : Int) * 742562103512873419601936940831750390625 := rfl
  have hBridge26 : ((q11EdgeS004G007082P07U ^ 2) + (q11EdgeS004G007082Y ^ 2)) = q11EdgeS004G007082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G007082P07AtanArgument_exact : q11EdgeS004G007082P07U / q11EdgeS004G007082Y = q11EdgeS004G007082P07AtanArgument := by
  have hBridge1 : q11EdgeS004G007082P07U = N3.frac (29165809277072501027) (27249992725005880625) := rfl
  have hBridge2 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
  have hInt3 : (27249992725005880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17174972233750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27479955574000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29165809277072501027 : Int) * 43599988360009409 * (17174972233750000000 : Int) = (29165809277072501027 : Int) * 27249992725005880625 * (27479955574000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G007082P07U / q11EdgeS004G007082Y) = N3.frac (29165809277072501027) (17174972233750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G007082P07AtanArgument = N3.frac (29165809277072501027) (17174972233750000000) := rfl
  have hInt10 : (17174972233750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17174972233750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29165809277072501027 : Int) * 17174972233750000000 = (29165809277072501027 : Int) * 17174972233750000000 := rfl
  have hBridge13 : (q11EdgeS004G007082P07U / q11EdgeS004G007082Y) = q11EdgeS004G007082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G007082P07LogK : Int := 1
def q11EdgeS004G007082P07LogDown : Rat := ((212040685767 : Rat) / 274877906944)
def q11EdgeS004G007082P07LogUp : Rat := ((848162743069 : Rat) / 1099511627776)
def q11EdgeS004G007082P07LogY : Rat := ((-62837221177 : Rat) / 486918592711)
theorem q11EdgeS004G007082P07LogK_exact : logRed q11EdgeS004G007082P07LogArgument = q11EdgeS004G007082P07LogK := by
  have hBridge1 : q11EdgeS004G007082P07LogArgument = N3.frac (1145624102016651829619805011356916054729) (742562103512873419601936940831750390625) := rfl
  have hInt2 : (742562103512873419601936940831750390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (218095311970268177967077024025947045369 : Int) * 1145624102016651829619805011356916054729 + (-336477238399290875449451059990307250816 : Int) * 742562103512873419601936940831750390625 = 1 := rfl
  have hBridge4 : q11EdgeS004G007082P07LogArgument.num = (1145624102016651829619805011356916054729 : Int) ∧ q11EdgeS004G007082P07LogArgument.den = (742562103512873419601936940831750390625 : Nat) := N3.canonical hInt2 (218095311970268177967077024025947045369) (-336477238399290875449451059990307250816) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1145624102016651829619805011356916054729 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1145624102016651829619805011356916054729 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1145624102016651829619805011356916054729 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 129 ≤ 742562103512873419601936940831750390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (742562103512873419601936940831750390625 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 742562103512873419601936940831750390625 = 129 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (742562103512873419601936940831750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (742562103512873419601936940831750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1145624102016651829619805011356916054729 : Int) * 1 * (742562103512873419601936940831750390625 : Int) = (1145624102016651829619805011356916054729 : Int) * 742562103512873419601936940831750390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G007082P07LogArgument / pow2z (0 : Int)) = N3.frac (1145624102016651829619805011356916054729) (742562103512873419601936940831750390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (742562103512873419601936940831750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 742562103512873419601936940831750390624 rfl
  have hInt41 : (4 : Int) * 742562103512873419601936940831750390625 < (1145624102016651829619805011356916054729 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 466623891998461810451667270743746601686 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G007082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 129 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G007082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G007082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1145624102016651829619805011356916054729 : Int) - (Nat.log2 742562103512873419601936940831750390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G007082P07LogArgument (0) he hBridge42
theorem q11EdgeS004G007082P07LogDown_exact : rdn (q11EdgeS004G007082P07LogArgument / pow2z q11EdgeS004G007082P07LogK) = q11EdgeS004G007082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G007082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P07LogArgument = N3.frac (1145624102016651829619805011356916054729) (742562103512873419601936940831750390625) := rfl
  have hInt10 : (742562103512873419601936940831750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1485124207025746839203873881663500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1145624102016651829619805011356916054729 : Int) * 1 * (1485124207025746839203873881663500781250 : Int) = (1145624102016651829619805011356916054729 : Int) * 742562103512873419601936940831750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P07LogArgument / pow2z q11EdgeS004G007082P07LogK) = N3.frac (1145624102016651829619805011356916054729) (1485124207025746839203873881663500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1485124207025746839203873881663500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (848162743068 : Int) * 1485124207025746839203873881663500781250 ≤ (1145624102016651829619805011356916054729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101380602232026481129288289709670677704 rfl
  have hInt18 : (1145624102016651829619805011356916054729 : Int) * 1099511627776 < ((848162743068 : Int)+1) * 1485124207025746839203873881663500781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1383743604793720358074585591953830103545 rfl
  have hBridge19 : (rdn (q11EdgeS004G007082P07LogArgument / pow2z q11EdgeS004G007082P07LogK)) = N3.frac (848162743068) 1099511627776 := root129_rdn_cert (848162743068 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P07LogDown = N3.frac (212040685767) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (848162743068 : Int) * 274877906944 = (212040685767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G007082P07LogArgument / pow2z q11EdgeS004G007082P07LogK)) = q11EdgeS004G007082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P07LogUp_exact : rup (q11EdgeS004G007082P07LogArgument / pow2z q11EdgeS004G007082P07LogK) = q11EdgeS004G007082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G007082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G007082P07LogK]
  have hBridge8 : pow2z q11EdgeS004G007082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P07LogArgument = N3.frac (1145624102016651829619805011356916054729) (742562103512873419601936940831750390625) := rfl
  have hInt10 : (742562103512873419601936940831750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1485124207025746839203873881663500781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1145624102016651829619805011356916054729 : Int) * 1 * (1485124207025746839203873881663500781250 : Int) = (1145624102016651829619805011356916054729 : Int) * 742562103512873419601936940831750390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P07LogArgument / pow2z q11EdgeS004G007082P07LogK) = N3.frac (1145624102016651829619805011356916054729) (1485124207025746839203873881663500781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1485124207025746839203873881663500781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((848162743069 : Int)-1) * 1485124207025746839203873881663500781250 < (1145624102016651829619805011356916054729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101380602232026481129288289709670677703 rfl
  have hInt18 : (1145624102016651829619805011356916054729 : Int) * 1099511627776 ≤ (848162743069 : Int) * 1485124207025746839203873881663500781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1383743604793720358074585591953830103546 rfl
  have hBridge19 : (rup (q11EdgeS004G007082P07LogArgument / pow2z q11EdgeS004G007082P07LogK)) = N3.frac (848162743069) 1099511627776 := root129_rup_cert (848162743069 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G007082P07LogUp = N3.frac (848162743069) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (848162743069 : Int) * 1099511627776 = (848162743069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G007082P07LogArgument / pow2z q11EdgeS004G007082P07LogK)) = q11EdgeS004G007082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G007082P07LogY_exact : logCoordinate q11EdgeS004G007082P07LogDown = q11EdgeS004G007082P07LogY := by
  have hBridge1 : q11EdgeS004G007082P07LogDown = N3.frac (212040685767) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((212040685767 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-62837221177 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G007082P07LogDown - (1 : Rat)) = N3.frac (-62837221177) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((212040685767 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (486918592711 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G007082P07LogDown + (1 : Rat)) = N3.frac (486918592711) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-62837221177 : Int) * 274877906944 * (486918592711 : Int) = (-62837221177 : Int) * 274877906944 * (486918592711 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G007082P07LogDown - (1 : Rat)) / (q11EdgeS004G007082P07LogDown + (1 : Rat))) = N3.frac (-62837221177) (486918592711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G007082P07LogDown = ((q11EdgeS004G007082P07LogDown - (1 : Rat)) / (q11EdgeS004G007082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G007082P07LogDown = N3.frac (-62837221177) (486918592711) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt23 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-62837221177 : Int) * 486918592711 = (-62837221177 : Int) * 486918592711 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G007082P07LogDown = q11EdgeS004G007082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G007082P07LogH0 : Rat := ((2610329476452299830164672862089460923949824570082047594372372967586230867979012250995506899827268469340460073716104826028 : Rat) / 2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465)
def q11EdgeS004G007082P07LogH1 : Rat := ((3686402591351637701916782175292799023095585753619582417001784742388947260470660050952708648678947 : Rat) / 10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665)
def q11EdgeS004G007082P07LogH2 : Rat := ((9347042134233151642972863750139196036366822315982707965108321313025924448 : Rat) / 46178666521724716143916333858687045029644166719633048951716106872513091865)
def q11EdgeS004G007082P07LogH3 : Rat := ((5638007777700541447094302539613288972800804744335 : Rat) / 38954592645270582304724458789474406753915185982613)
def q11EdgeS004G007082P07LogH4 : Rat := ((2643523522491492681012692 : Rat) / 23471881876838409530622579)
def q11EdgeS004G007082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P07LogP1 : Rat := ((3948516365247217265329 : Rat) / 237089715927660702329521)
def q11EdgeS004G007082P07LogP2 : Rat := ((15590781486625096060785323594446749185478241 : Rat) / 56211533398658848924566318599530168476068089441)
def q11EdgeS004G007082P07LogP3 : Rat := ((61560455846932530779173342402102890335068720924261853939053206289 : Rat) / 13327176485346238425372679324296405491960798476084574012039280482687761)
def q11EdgeS004G007082P07LogP4 : Rat := ((243072467363691840379317452518848028197723614416588329517773194496561779779195884454081 : Rat) / 3159736487028539243059426083152199499378340340237811473332359992462683986644337960003975692481)
def q11EdgeS004G007082P07LogP5 : Rat := ((959775615326557349213127267644827948949965559631234059027974623425362342136781472397501855536914368893857649 : Rat) / 749141026115860934736383193311308388857018291223741449290676456441035118957170626231965262062812835511330655824031601)
def q11EdgeS004G007082P07LogP6 : Rat := ((3789689724082129615429542656303894757133519806380429549918100555166176014294637373154325443777156753158083062345711275651189151521 : Rat) / 177613633071565716426780279551622041314657413204750078714023389472639760407222737641076912370382939041109612665334415938454447491634619193121)
theorem q11EdgeS004G007082P07LogH6_exact : hsum (q11EdgeS004G007082P07LogY ^ 2) 6 0 = q11EdgeS004G007082P07LogH6 := by
  have hBridge1 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt2 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge6 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge8 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G007082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G007082P07LogH5_exact : hsum (q11EdgeS004G007082P07LogY ^ 2) 5 1 = q11EdgeS004G007082P07LogH5 := by
  have hBridge1 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt2 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge6 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge8 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3948516365247217265329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 237089715927660702329521 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH6)) = q11EdgeS004G007082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P07LogY ^ 2) 5 0 q11EdgeS004G007082P07LogH6 q11EdgeS004G007082P07LogH5 q11EdgeS004G007082P07LogH6_exact hBridge32
theorem q11EdgeS004G007082P07LogH4_exact : hsum (q11EdgeS004G007082P07LogY ^ 2) 4 2 = q11EdgeS004G007082P07LogH4 := by
  have hBridge1 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt2 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge6 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge8 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P07LogH4 = N3.frac (2643523522491492681012692) (23471881876838409530622579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2607986875204267725624731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3948516365247217265329 : Int) * (1 : Int) * (2607986875204267725624731 : Int) = (3948516365247217265329 : Int) * 237089715927660702329521 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH5) = N3.frac (3948516365247217265329) (2607986875204267725624731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2607986875204267725624731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23471881876838409530622579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2607986875204267725624731 + (3948516365247217265329 : Int) * 9) * (23471881876838409530622579 : Int) = (2643523522491492681012692 : Int) * 9 * 2607986875204267725624731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH5)) = N3.frac (2643523522491492681012692) (23471881876838409530622579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23471881876838409530622579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23471881876838409530622579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2643523522491492681012692 : Int) * 23471881876838409530622579 = (2643523522491492681012692 : Int) * 23471881876838409530622579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH5)) = q11EdgeS004G007082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P07LogY ^ 2) 4 1 q11EdgeS004G007082P07LogH5 q11EdgeS004G007082P07LogH4 q11EdgeS004G007082P07LogH5_exact hBridge32
theorem q11EdgeS004G007082P07LogH3_exact : hsum (q11EdgeS004G007082P07LogY ^ 2) 3 3 = q11EdgeS004G007082P07LogH3 := by
  have hBridge1 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt2 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge6 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge8 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P07LogH3 = N3.frac (5638007777700541447094302539613288972800804744335) (38954592645270582304724458789474406753915185982613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P07LogH4 = N3.frac (2643523522491492681012692) (23471881876838409530622579) := rfl
  have hInt19 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23471881876838409530622579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5564941806467226043532065541353486679130740854659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3948516365247217265329 : Int) * (2643523522491492681012692 : Int) * (5564941806467226043532065541353486679130740854659 : Int) = (10437995890473629080319571179971756238580555668 : Int) * 237089715927660702329521 * 23471881876838409530622579 := rfl
  have hBridge23 : ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH4) = N3.frac (10437995890473629080319571179971756238580555668) (5564941806467226043532065541353486679130740854659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5564941806467226043532065541353486679130740854659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38954592645270582304724458789474406753915185982613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5564941806467226043532065541353486679130740854659 + (10437995890473629080319571179971756238580555668 : Int) * 7) * (38954592645270582304724458789474406753915185982613 : Int) = (5638007777700541447094302539613288972800804744335 : Int) * 7 * 5564941806467226043532065541353486679130740854659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH4)) = N3.frac (5638007777700541447094302539613288972800804744335) (38954592645270582304724458789474406753915185982613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38954592645270582304724458789474406753915185982613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38954592645270582304724458789474406753915185982613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5638007777700541447094302539613288972800804744335 : Int) * 38954592645270582304724458789474406753915185982613 = (5638007777700541447094302539613288972800804744335 : Int) * 38954592645270582304724458789474406753915185982613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH4)) = q11EdgeS004G007082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P07LogY ^ 2) 3 2 q11EdgeS004G007082P07LogH4 q11EdgeS004G007082P07LogH3 q11EdgeS004G007082P07LogH4_exact hBridge32
theorem q11EdgeS004G007082P07LogH2_exact : hsum (q11EdgeS004G007082P07LogY ^ 2) 2 4 = q11EdgeS004G007082P07LogH2 := by
  have hBridge1 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt2 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge6 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge8 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P07LogH2 = N3.frac (9347042134233151642972863750139196036366822315982707965108321313025924448) (46178666521724716143916333858687045029644166719633048951716106872513091865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P07LogH3 = N3.frac (5638007777700541447094302539613288972800804744335) (38954592645270582304724458789474406753915185982613) := rfl
  have hInt19 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38954592645270582304724458789474406753915185982613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9235733304344943228783266771737409005928833343926609790343221374502618373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3948516365247217265329 : Int) * (5638007777700541447094302539613288972800804744335 : Int) * (9235733304344943228783266771737409005928833343926609790343221374502618373 : Int) = (22261765977641682837919395680357406087597794411219634953019987704661215 : Int) * 237089715927660702329521 * 38954592645270582304724458789474406753915185982613 := rfl
  have hBridge23 : ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH3) = N3.frac (22261765977641682837919395680357406087597794411219634953019987704661215) (9235733304344943228783266771737409005928833343926609790343221374502618373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9235733304344943228783266771737409005928833343926609790343221374502618373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46178666521724716143916333858687045029644166719633048951716106872513091865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9235733304344943228783266771737409005928833343926609790343221374502618373 + (22261765977641682837919395680357406087597794411219634953019987704661215 : Int) * 5) * (46178666521724716143916333858687045029644166719633048951716106872513091865 : Int) = (9347042134233151642972863750139196036366822315982707965108321313025924448 : Int) * 5 * 9235733304344943228783266771737409005928833343926609790343221374502618373 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH3)) = N3.frac (9347042134233151642972863750139196036366822315982707965108321313025924448) (46178666521724716143916333858687045029644166719633048951716106872513091865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46178666521724716143916333858687045029644166719633048951716106872513091865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46178666521724716143916333858687045029644166719633048951716106872513091865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9347042134233151642972863750139196036366822315982707965108321313025924448 : Int) * 46178666521724716143916333858687045029644166719633048951716106872513091865 = (9347042134233151642972863750139196036366822315982707965108321313025924448 : Int) * 46178666521724716143916333858687045029644166719633048951716106872513091865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH3)) = q11EdgeS004G007082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P07LogY ^ 2) 2 3 q11EdgeS004G007082P07LogH3 q11EdgeS004G007082P07LogH2 q11EdgeS004G007082P07LogH3_exact hBridge32
theorem q11EdgeS004G007082P07LogH1_exact : hsum (q11EdgeS004G007082P07LogY ^ 2) 1 5 = q11EdgeS004G007082P07LogH1 := by
  have hBridge1 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt2 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge6 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge8 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P07LogH1 = N3.frac (3686402591351637701916782175292799023095585753619582417001784742388947260470660050952708648678947) (10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P07LogH2 = N3.frac (9347042134233151642972863750139196036366822315982707965108321313025924448) (46178666521724716143916333858687045029644166719633048951716106872513091865) := rfl
  have hInt19 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46178666521724716143916333858687045029644166719633048951716106872513091865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3948516365247217265329 : Int) * (9347042134233151642972863750139196036366822315982707965108321313025924448 : Int) * (10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665 : Int) = (36906948833674876183145049252008601313602660644910165302908951094547255896449707148116723863392 : Int) * 237089715927660702329521 * 46178666521724716143916333858687045029644166719633048951716106872513091865 := rfl
  have hBridge23 : ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH2) = N3.frac (36906948833674876183145049252008601313602660644910165302908951094547255896449707148116723863392) (10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665 + (36906948833674876183145049252008601313602660644910165302908951094547255896449707148116723863392 : Int) * 3) * (10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665 : Int) = (3686402591351637701916782175292799023095585753619582417001784742388947260470660050952708648678947 : Int) * 3 * 10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH2)) = N3.frac (3686402591351637701916782175292799023095585753619582417001784742388947260470660050952708648678947) (10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3686402591351637701916782175292799023095585753619582417001784742388947260470660050952708648678947 : Int) * 10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665 = (3686402591351637701916782175292799023095585753619582417001784742388947260470660050952708648678947 : Int) * 10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH2)) = q11EdgeS004G007082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P07LogY ^ 2) 1 4 q11EdgeS004G007082P07LogH2 q11EdgeS004G007082P07LogH1 q11EdgeS004G007082P07LogH2_exact hBridge32
theorem q11EdgeS004G007082P07LogH0_exact : hsum (q11EdgeS004G007082P07LogY ^ 2) 0 6 = q11EdgeS004G007082P07LogH0 := by
  have hBridge1 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt2 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge6 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge8 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G007082P07LogH0 = N3.frac (2610329476452299830164672862089460923949824570082047594372372967586230867979012250995506899827268469340460073716104826028) (2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G007082P07LogH1 = N3.frac (3686402591351637701916782175292799023095585753619582417001784742388947260470660050952708648678947) (10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665) := rfl
  have hInt19 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3948516365247217265329 : Int) * (3686402591351637701916782175292799023095585753619582417001784742388947260470660050952708648678947 : Int) * (2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465 : Int) = (14555820960841691303105097265777356560256190991783472580179046018044180792416031101747266779621994293699351285835328563 : Int) * 237089715927660702329521 * 10948486927553888477200911378122371265345949278924016755096627373883200013722631031413775774446665 := rfl
  have hBridge23 : ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH1) = N3.frac (14555820960841691303105097265777356560256190991783472580179046018044180792416031101747266779621994293699351285835328563) (2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465 + (14555820960841691303105097265777356560256190991783472580179046018044180792416031101747266779621994293699351285835328563 : Int) * 1) * (2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465 : Int) = (2610329476452299830164672862089460923949824570082047594372372967586230867979012250995506899827268469340460073716104826028 : Int) * 1 * 2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH1)) = N3.frac (2610329476452299830164672862089460923949824570082047594372372967586230867979012250995506899827268469340460073716104826028) (2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2610329476452299830164672862089460923949824570082047594372372967586230867979012250995506899827268469340460073716104826028 : Int) * 2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465 = (2610329476452299830164672862089460923949824570082047594372372967586230867979012250995506899827268469340460073716104826028 : Int) * 2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G007082P07LogY ^ 2) * q11EdgeS004G007082P07LogH1)) = q11EdgeS004G007082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G007082P07LogY ^ 2) 0 5 q11EdgeS004G007082P07LogH1 q11EdgeS004G007082P07LogH0 q11EdgeS004G007082P07LogH1_exact hBridge32
theorem q11EdgeS004G007082P07LogP0_exact : (q11EdgeS004G007082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P07LogP0 := by
  have hBridge1 : q11EdgeS004G007082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G007082P07LogP1_exact : (q11EdgeS004G007082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P07LogP1 := by
  have hBridge1 : q11EdgeS004G007082P07LogP1 = N3.frac (3948516365247217265329) (237089715927660702329521) := rfl
  have hBridge2 : q11EdgeS004G007082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt4 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge8 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge10 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3948516365247217265329 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 1 * 237089715927660702329521 := rfl
  have hBridge15 : (q11EdgeS004G007082P07LogP0 * (q11EdgeS004G007082P07LogY ^ 2)) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3948516365247217265329 : Int) * 237089715927660702329521 = (3948516365247217265329 : Int) * 237089715927660702329521 := rfl
  have hBridge19 : (q11EdgeS004G007082P07LogP0 * (q11EdgeS004G007082P07LogY ^ 2)) = q11EdgeS004G007082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P07LogY ^ 2) 0 q11EdgeS004G007082P07LogP0 q11EdgeS004G007082P07LogP1 q11EdgeS004G007082P07LogP0_exact hBridge19
theorem q11EdgeS004G007082P07LogP2_exact : (q11EdgeS004G007082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P07LogP2 := by
  have hBridge1 : q11EdgeS004G007082P07LogP2 = N3.frac (15590781486625096060785323594446749185478241) (56211533398658848924566318599530168476068089441) := rfl
  have hBridge2 : q11EdgeS004G007082P07LogP1 = N3.frac (3948516365247217265329) (237089715927660702329521) := rfl
  have hBridge3 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt4 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge8 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge10 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge9.trans hBridge8
  have hInt11 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (56211533398658848924566318599530168476068089441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3948516365247217265329 : Int) * (3948516365247217265329 : Int) * (56211533398658848924566318599530168476068089441 : Int) = (15590781486625096060785323594446749185478241 : Int) * 237089715927660702329521 * 237089715927660702329521 := rfl
  have hBridge15 : (q11EdgeS004G007082P07LogP1 * (q11EdgeS004G007082P07LogY ^ 2)) = N3.frac (15590781486625096060785323594446749185478241) (56211533398658848924566318599530168476068089441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (56211533398658848924566318599530168476068089441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (56211533398658848924566318599530168476068089441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15590781486625096060785323594446749185478241 : Int) * 56211533398658848924566318599530168476068089441 = (15590781486625096060785323594446749185478241 : Int) * 56211533398658848924566318599530168476068089441 := rfl
  have hBridge19 : (q11EdgeS004G007082P07LogP1 * (q11EdgeS004G007082P07LogY ^ 2)) = q11EdgeS004G007082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P07LogY ^ 2) 1 q11EdgeS004G007082P07LogP1 q11EdgeS004G007082P07LogP2 q11EdgeS004G007082P07LogP1_exact hBridge19
theorem q11EdgeS004G007082P07LogP3_exact : (q11EdgeS004G007082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P07LogP3 := by
  have hBridge1 : q11EdgeS004G007082P07LogP3 = N3.frac (61560455846932530779173342402102890335068720924261853939053206289) (13327176485346238425372679324296405491960798476084574012039280482687761) := rfl
  have hBridge2 : q11EdgeS004G007082P07LogP2 = N3.frac (15590781486625096060785323594446749185478241) (56211533398658848924566318599530168476068089441) := rfl
  have hBridge3 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt4 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge8 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge10 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge9.trans hBridge8
  have hInt11 : (56211533398658848924566318599530168476068089441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13327176485346238425372679324296405491960798476084574012039280482687761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15590781486625096060785323594446749185478241 : Int) * (3948516365247217265329 : Int) * (13327176485346238425372679324296405491960798476084574012039280482687761 : Int) = (61560455846932530779173342402102890335068720924261853939053206289 : Int) * 56211533398658848924566318599530168476068089441 * 237089715927660702329521 := rfl
  have hBridge15 : (q11EdgeS004G007082P07LogP2 * (q11EdgeS004G007082P07LogY ^ 2)) = N3.frac (61560455846932530779173342402102890335068720924261853939053206289) (13327176485346238425372679324296405491960798476084574012039280482687761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13327176485346238425372679324296405491960798476084574012039280482687761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13327176485346238425372679324296405491960798476084574012039280482687761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61560455846932530779173342402102890335068720924261853939053206289 : Int) * 13327176485346238425372679324296405491960798476084574012039280482687761 = (61560455846932530779173342402102890335068720924261853939053206289 : Int) * 13327176485346238425372679324296405491960798476084574012039280482687761 := rfl
  have hBridge19 : (q11EdgeS004G007082P07LogP2 * (q11EdgeS004G007082P07LogY ^ 2)) = q11EdgeS004G007082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P07LogY ^ 2) 2 q11EdgeS004G007082P07LogP2 q11EdgeS004G007082P07LogP3 q11EdgeS004G007082P07LogP2_exact hBridge19
theorem q11EdgeS004G007082P07LogP4_exact : (q11EdgeS004G007082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P07LogP4 := by
  have hBridge1 : q11EdgeS004G007082P07LogP4 = N3.frac (243072467363691840379317452518848028197723614416588329517773194496561779779195884454081) (3159736487028539243059426083152199499378340340237811473332359992462683986644337960003975692481) := rfl
  have hBridge2 : q11EdgeS004G007082P07LogP3 = N3.frac (61560455846932530779173342402102890335068720924261853939053206289) (13327176485346238425372679324296405491960798476084574012039280482687761) := rfl
  have hBridge3 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt4 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge8 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge10 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge9.trans hBridge8
  have hInt11 : (13327176485346238425372679324296405491960798476084574012039280482687761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3159736487028539243059426083152199499378340340237811473332359992462683986644337960003975692481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61560455846932530779173342402102890335068720924261853939053206289 : Int) * (3948516365247217265329 : Int) * (3159736487028539243059426083152199499378340340237811473332359992462683986644337960003975692481 : Int) = (243072467363691840379317452518848028197723614416588329517773194496561779779195884454081 : Int) * 13327176485346238425372679324296405491960798476084574012039280482687761 * 237089715927660702329521 := rfl
  have hBridge15 : (q11EdgeS004G007082P07LogP3 * (q11EdgeS004G007082P07LogY ^ 2)) = N3.frac (243072467363691840379317452518848028197723614416588329517773194496561779779195884454081) (3159736487028539243059426083152199499378340340237811473332359992462683986644337960003975692481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3159736487028539243059426083152199499378340340237811473332359992462683986644337960003975692481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3159736487028539243059426083152199499378340340237811473332359992462683986644337960003975692481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (243072467363691840379317452518848028197723614416588329517773194496561779779195884454081 : Int) * 3159736487028539243059426083152199499378340340237811473332359992462683986644337960003975692481 = (243072467363691840379317452518848028197723614416588329517773194496561779779195884454081 : Int) * 3159736487028539243059426083152199499378340340237811473332359992462683986644337960003975692481 := rfl
  have hBridge19 : (q11EdgeS004G007082P07LogP3 * (q11EdgeS004G007082P07LogY ^ 2)) = q11EdgeS004G007082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P07LogY ^ 2) 3 q11EdgeS004G007082P07LogP3 q11EdgeS004G007082P07LogP4 q11EdgeS004G007082P07LogP3_exact hBridge19
theorem q11EdgeS004G007082P07LogP5_exact : (q11EdgeS004G007082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P07LogP5 := by
  have hBridge1 : q11EdgeS004G007082P07LogP5 = N3.frac (959775615326557349213127267644827948949965559631234059027974623425362342136781472397501855536914368893857649) (749141026115860934736383193311308388857018291223741449290676456441035118957170626231965262062812835511330655824031601) := rfl
  have hBridge2 : q11EdgeS004G007082P07LogP4 = N3.frac (243072467363691840379317452518848028197723614416588329517773194496561779779195884454081) (3159736487028539243059426083152199499378340340237811473332359992462683986644337960003975692481) := rfl
  have hBridge3 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt4 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge8 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge10 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge9.trans hBridge8
  have hInt11 : (3159736487028539243059426083152199499378340340237811473332359992462683986644337960003975692481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (749141026115860934736383193311308388857018291223741449290676456441035118957170626231965262062812835511330655824031601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (243072467363691840379317452518848028197723614416588329517773194496561779779195884454081 : Int) * (3948516365247217265329 : Int) * (749141026115860934736383193311308388857018291223741449290676456441035118957170626231965262062812835511330655824031601 : Int) = (959775615326557349213127267644827948949965559631234059027974623425362342136781472397501855536914368893857649 : Int) * 3159736487028539243059426083152199499378340340237811473332359992462683986644337960003975692481 * 237089715927660702329521 := rfl
  have hBridge15 : (q11EdgeS004G007082P07LogP4 * (q11EdgeS004G007082P07LogY ^ 2)) = N3.frac (959775615326557349213127267644827948949965559631234059027974623425362342136781472397501855536914368893857649) (749141026115860934736383193311308388857018291223741449290676456441035118957170626231965262062812835511330655824031601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (749141026115860934736383193311308388857018291223741449290676456441035118957170626231965262062812835511330655824031601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (749141026115860934736383193311308388857018291223741449290676456441035118957170626231965262062812835511330655824031601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (959775615326557349213127267644827948949965559631234059027974623425362342136781472397501855536914368893857649 : Int) * 749141026115860934736383193311308388857018291223741449290676456441035118957170626231965262062812835511330655824031601 = (959775615326557349213127267644827948949965559631234059027974623425362342136781472397501855536914368893857649 : Int) * 749141026115860934736383193311308388857018291223741449290676456441035118957170626231965262062812835511330655824031601 := rfl
  have hBridge19 : (q11EdgeS004G007082P07LogP4 * (q11EdgeS004G007082P07LogY ^ 2)) = q11EdgeS004G007082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P07LogY ^ 2) 4 q11EdgeS004G007082P07LogP4 q11EdgeS004G007082P07LogP5 q11EdgeS004G007082P07LogP4_exact hBridge19
theorem q11EdgeS004G007082P07LogP6_exact : (q11EdgeS004G007082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P07LogP6 := by
  have hBridge1 : q11EdgeS004G007082P07LogP6 = N3.frac (3789689724082129615429542656303894757133519806380429549918100555166176014294637373154325443777156753158083062345711275651189151521) (177613633071565716426780279551622041314657413204750078714023389472639760407222737641076912370382939041109612665334415938454447491634619193121) := rfl
  have hBridge2 : q11EdgeS004G007082P07LogP5 = N3.frac (959775615326557349213127267644827948949965559631234059027974623425362342136781472397501855536914368893857649) (749141026115860934736383193311308388857018291223741449290676456441035118957170626231965262062812835511330655824031601) := rfl
  have hBridge3 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hInt4 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge8 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge10 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge9.trans hBridge8
  have hInt11 : (749141026115860934736383193311308388857018291223741449290676456441035118957170626231965262062812835511330655824031601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (177613633071565716426780279551622041314657413204750078714023389472639760407222737641076912370382939041109612665334415938454447491634619193121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (959775615326557349213127267644827948949965559631234059027974623425362342136781472397501855536914368893857649 : Int) * (3948516365247217265329 : Int) * (177613633071565716426780279551622041314657413204750078714023389472639760407222737641076912370382939041109612665334415938454447491634619193121 : Int) = (3789689724082129615429542656303894757133519806380429549918100555166176014294637373154325443777156753158083062345711275651189151521 : Int) * 749141026115860934736383193311308388857018291223741449290676456441035118957170626231965262062812835511330655824031601 * 237089715927660702329521 := rfl
  have hBridge15 : (q11EdgeS004G007082P07LogP5 * (q11EdgeS004G007082P07LogY ^ 2)) = N3.frac (3789689724082129615429542656303894757133519806380429549918100555166176014294637373154325443777156753158083062345711275651189151521) (177613633071565716426780279551622041314657413204750078714023389472639760407222737641076912370382939041109612665334415938454447491634619193121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (177613633071565716426780279551622041314657413204750078714023389472639760407222737641076912370382939041109612665334415938454447491634619193121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (177613633071565716426780279551622041314657413204750078714023389472639760407222737641076912370382939041109612665334415938454447491634619193121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3789689724082129615429542656303894757133519806380429549918100555166176014294637373154325443777156753158083062345711275651189151521 : Int) * 177613633071565716426780279551622041314657413204750078714023389472639760407222737641076912370382939041109612665334415938454447491634619193121 = (3789689724082129615429542656303894757133519806380429549918100555166176014294637373154325443777156753158083062345711275651189151521 : Int) * 177613633071565716426780279551622041314657413204750078714023389472639760407222737641076912370382939041109612665334415938454447491634619193121 := rfl
  have hBridge19 : (q11EdgeS004G007082P07LogP5 * (q11EdgeS004G007082P07LogY ^ 2)) = q11EdgeS004G007082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P07LogY ^ 2) 5 q11EdgeS004G007082P07LogP5 q11EdgeS004G007082P07LogP6 q11EdgeS004G007082P07LogP5_exact hBridge19
def q11EdgeS004G007082P07LogPositive : QI := ⟨((238373200873 : Rat) / 549755813888), ((14898325055 : Rat) / 34359738368)⟩
theorem q11EdgeS004G007082P07LogPositive_exact : logPos q11EdgeS004G007082P07LogArgument q11EdgeS004G007082P07LogK = q11EdgeS004G007082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G007082P07LogArgument q11EdgeS004G007082P07LogK q11EdgeS004G007082P07LogDown q11EdgeS004G007082P07LogUp q11EdgeS004G007082P07LogY q11EdgeS004G007082P07LogH0 q11EdgeS004G007082P07LogP6 q11EdgeS004G007082P07LogPositive
    q11EdgeS004G007082P07LogDown_exact q11EdgeS004G007082P07LogUp_exact q11EdgeS004G007082P07LogY_exact q11EdgeS004G007082P07LogH0_exact q11EdgeS004G007082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P07LogDown = N3.frac (212040685767) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G007082P07LogUp = N3.frac (848162743069) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082P07LogY = N3.frac (-62837221177) (486918592711) := rfl
  have hBridge7 : q11EdgeS004G007082P07LogH0 = N3.frac (2610329476452299830164672862089460923949824570082047594372372967586230867979012250995506899827268469340460073716104826028) (2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465) := rfl
  have hBridge8 : q11EdgeS004G007082P07LogP6 = N3.frac (3789689724082129615429542656303894757133519806380429549918100555166176014294637373154325443777156753158083062345711275651189151521) (177613633071565716426780279551622041314657413204750078714023389472639760407222737641076912370382939041109612665334415938454447491634619193121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (212040685767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212040685766 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G007082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (486918592711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486918592710 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-62837221177 : Int) * 1 < (0 : Int) * 486918592711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62837221176 rfl
  have hBridge16 : q11EdgeS004G007082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G007082P07LogY) = N3.frac (62837221177) (486918592711) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-62837221177) (486918592711))
  have hInt18 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-62837221177 : Int) * (2610329476452299830164672862089460923949824570082047594372372967586230867979012250995506899827268469340460073716104826028 : Int) * (1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615 : Int) = (-164025850656675777718377084966965074438933902960594561724617580662551840870981879809797305497675651903704732967036603260038542394956 : Int) * 486918592711 * 2595773655491458138861567764823683567389568379090264121792193921568186687186596219893759633047646475046760722430269497465 := rfl
  have hBridge22 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogH0) = N3.frac (-164025850656675777718377084966965074438933902960594561724617580662551840870981879809797305497675651903704732967036603260038542394956) (1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-164025850656675777718377084966965074438933902960594561724617580662551840870981879809797305497675651903704732967036603260038542394956 : Int) * (1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615 : Int) = (-328051701313351555436754169933930148877867805921189123449235161325103681741963759619594610995351303807409465934073206520077084789912 : Int) * 1 * 1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogH0)) = N3.frac (-328051701313351555436754169933930148877867805921189123449235161325103681741963759619594610995351303807409465934073206520077084789912) (1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (177613633071565716426780279551622041314657413204750078714023389472639760407222737641076912370382939041109612665334415938454447491634619193121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86483380261494706991882349192082974434302087974740536827898745422756004575749111692113937997899927874061192374898935622947367961005772722522867651941031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62837221177 : Int) * (3789689724082129615429542656303894757133519806380429549918100555166176014294637373154325443777156753158083062345711275651189151521 : Int) * (86483380261494706991882349192082974434302087974740536827898745422756004575749111692113937997899927874061192374898935622947367961005772722522867651941031 : Int) = (238133571384352881957928123754123928180529682594037267432470246820703492199544442261908630064863877198393658633954939865476587417188042960217 : Int) * 486918592711 * 177613633071565716426780279551622041314657413204750078714023389472639760407222737641076912370382939041109612665334415938454447491634619193121 := rfl
  have hBridge32 : ((-q11EdgeS004G007082P07LogY) * q11EdgeS004G007082P07LogP6) = N3.frac (238133571384352881957928123754123928180529682594037267432470246820703492199544442261908630064863877198393658633954939865476587417188042960217) (86483380261494706991882349192082974434302087974740536827898745422756004575749111692113937997899927874061192374898935622947367961005772722522867651941031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (486918592711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-62837221177 : Int) * (-62837221177 : Int) * (237089715927660702329521 : Int) = (3948516365247217265329 : Int) * 486918592711 * 486918592711 := rfl
  have hBridge37 : (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) = N3.frac (3948516365247217265329) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G007082P07LogY ^ 2) = (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogY) := pow_two q11EdgeS004G007082P07LogY
  have hBridge39 : (q11EdgeS004G007082P07LogY ^ 2) = N3.frac (3948516365247217265329) (237089715927660702329521) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 237089715927660702329521 - (3948516365247217265329 : Int) * 1) * (237089715927660702329521 : Int) = (233141199562413485064192 : Int) * 1 * 237089715927660702329521 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G007082P07LogY ^ 2)) = N3.frac (233141199562413485064192) (237089715927660702329521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (86483380261494706991882349192082974434302087974740536827898745422756004575749111692113937997899927874061192374898935622947367961005772722522867651941031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (237089715927660702329521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (85043077205968669219107841307632510277960222444601842408718047420777495425498287983615689895278105124332901491166711614647534246683065440725634448883712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (233141199562413485064192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (238133571384352881957928123754123928180529682594037267432470246820703492199544442261908630064863877198393658633954939865476587417188042960217 : Int) * 237089715927660702329521 * (85043077205968669219107841307632510277960222444601842408718047420777495425498287983615689895278105124332901491166711614647534246683065440725634448883712 : Int) = (238133571384352881957928123754123928180529682594037267432470246820703492199544442261908630064863877198393658633954939865476587417188042960217 : Int) * 86483380261494706991882349192082974434302087974740536827898745422756004575749111692113937997899927874061192374898935622947367961005772722522867651941031 * (233141199562413485064192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G007082P07LogY) * q11EdgeS004G007082P07LogP6) / ((1 : Rat) - (q11EdgeS004G007082P07LogY ^ 2))) = N3.frac (238133571384352881957928123754123928180529682594037267432470246820703492199544442261908630064863877198393658633954939865476587417188042960217) (85043077205968669219107841307632510277960222444601842408718047420777495425498287983615689895278105124332901491166711614647534246683065440725634448883712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (85043077205968669219107841307632510277960222444601842408718047420777495425498287983615689895278105124332901491166711614647534246683065440725634448883712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (42521538602984334609553920653816255138980111222300921204359023710388747712749143991807844947639052562166450745583355807323767123341532720362817224441856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (238133571384352881957928123754123928180529682594037267432470246820703492199544442261908630064863877198393658633954939865476587417188042960217 : Int) * (42521538602984334609553920653816255138980111222300921204359023710388747712749143991807844947639052562166450745583355807323767123341532720362817224441856 : Int) = (238133571384352881957928123754123928180529682594037267432470246820703492199544442261908630064863877198393658633954939865476587417188042960217 : Int) * 1 * 85043077205968669219107841307632510277960222444601842408718047420777495425498287983615689895278105124332901491166711614647534246683065440725634448883712 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G007082P07LogY) * q11EdgeS004G007082P07LogP6) / ((1 : Rat) - (q11EdgeS004G007082P07LogY ^ 2)))) = N3.frac (238133571384352881957928123754123928180529682594037267432470246820703492199544442261908630064863877198393658633954939865476587417188042960217) (42521538602984334609553920653816255138980111222300921204359023710388747712749143991807844947639052562166450745583355807323767123341532720362817224441856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G007082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G007082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G007082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G007082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((848162743069 : Int) * 274877906944 - (212040685767 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G007082P07LogUp - q11EdgeS004G007082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (848162743068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (212040685767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (848162743068 : Int) = (1 : Int) * 1099511627776 * (212040685767 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G007082P07LogUp - q11EdgeS004G007082P07LogDown) / q11EdgeS004G007082P07LogDown) = N3.frac (1) (848162743068) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (42521538602984334609553920653816255138980111222300921204359023710388747712749143991807844947639052562166450745583355807323767123341532720362817224441856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-328051701313351555436754169933930148877867805921189123449235161325103681741963759619594610995351303807409465934073206520077084789912 : Int) * 42521538602984334609553920653816255138980111222300921204359023710388747712749143991807844947639052562166450745583355807323767123341532720362817224441856 - (238133571384352881957928123754123928180529682594037267432470246820703492199544442261908630064863877198393658633954939865476587417188042960217 : Int) * 1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615) * (49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680 : Int) = (-12747061194055937101602136908779490072778447018604286443549679978078776641490899640635446469334738386139679580572811304695802935822300422260133687978055819 : Int) * 1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615 * 42521538602984334609553920653816255138980111222300921204359023710388747712749143991807844947639052562166450745583355807323767123341532720362817224441856 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P07LogY) * q11EdgeS004G007082P07LogP6) / ((1 : Rat) - (q11EdgeS004G007082P07LogY ^ 2))))) = N3.frac (-12747061194055937101602136908779490072778447018604286443549679978078776641490899640635446469334738386139679580572811304695802935822300422260133687978055819) (49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G007082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4683721264500322959331014476314332455208018156219250105956523169088268624136472827009016124203024455003953038325193019624610045190760640336900128768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-12747061194055937101602136908779490072778447018604286443549679978078776641490899640635446469334738386139679580572811304695802935822300422260133687978055819 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680) * (4683721264500322959331014476314332455208018156219250105956523169088268624136472827009016124203024455003953038325193019624610045190760640336900128768000000000000000000000 : Int) = (2030853701974067451903696721341040072256504850547839067239176577449208988688824665153504193019875223411837540968826988630566371721219705304498022190785756272051904961381 : Int) * 49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P07LogY) * q11EdgeS004G007082P07LogP6) / ((1 : Rat) - (q11EdgeS004G007082P07LogY ^ 2))))) + ((q11EdgeS004G007082P07LogK : Rat) * L2.lo)) = N3.frac (2030853701974067451903696721341040072256504850547839067239176577449208988688824665153504193019875223411837540968826988630566371721219705304498022190785756272051904961381) (4683721264500322959331014476314332455208018156219250105956523169088268624136472827009016124203024455003953038325193019624610045190760640336900128768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (42521538602984334609553920653816255138980111222300921204359023710388747712749143991807844947639052562166450745583355807323767123341532720362817224441856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-328051701313351555436754169933930148877867805921189123449235161325103681741963759619594610995351303807409465934073206520077084789912 : Int) * 42521538602984334609553920653816255138980111222300921204359023710388747712749143991807844947639052562166450745583355807323767123341532720362817224441856 + (238133571384352881957928123754123928180529682594037267432470246820703492199544442261908630064863877198393658633954939865476587417188042960217 : Int) * 1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615) * (49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680 : Int) = (-12747061193505848551704281751456676106906420744507262876757453890309770371335074573654498807709729450689844024244521953251367024733049505326429308739954549 : Int) * 1263930455328188934055841795691109811676504767048336764624349371475189771953022607252861742454459789640408508884896515534126981977615 * 42521538602984334609553920653816255138980111222300921204359023710388747712749143991807844947639052562166450745583355807323767123341532720362817224441856 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P07LogY) * q11EdgeS004G007082P07LogP6) / ((1 : Rat) - (q11EdgeS004G007082P07LogY ^ 2))))) = N3.frac (-12747061193505848551704281751456676106906420744507262876757453890309770371335074573654498807709729450689844024244521953251367024733049505326429308739954549) (49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (848162743068 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12747061193505848551704281751456676106906420744507262876757453890309770371335074573654498807709729450689844024244521953251367024733049505326429308739954549 : Int) * 848162743068 + (1 : Int) * 49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680) * (49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680 : Int) = (-12747061193447944125357050173657434067970492954010246269759473038520372715060257556631224886147066052436494908875427615696798961132372904158375571896444789 : Int) * 49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680 * 848162743068 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P07LogY) * q11EdgeS004G007082P07LogP6) / ((1 : Rat) - (q11EdgeS004G007082P07LogY ^ 2))))) + ((q11EdgeS004G007082P07LogUp - q11EdgeS004G007082P07LogDown) / q11EdgeS004G007082P07LogDown)) = N3.frac (-12747061193447944125357050173657434067970492954010246269759473038520372715060257556631224886147066052436494908875427615696798961132372904158375571896444789) (49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G007082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4683721264500322959331014476314332455208018156219250105956523169088268624136472827009016124203024455003953038325193019624610045190760640336900128768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12747061193447944125357050173657434067970492954010246269759473038520372715060257556631224886147066052436494908875427615696798961132372904158375571896444789 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680) * (4683721264500322959331014476314332455208018156219250105956523169088268624136472827009016124203024455003953038325193019624610045190760640336900128768000000000000000000000 : Int) = (2030853702032050180508413891313317037520061220610590641610107150723836816373387038924191352252577249303496584529990585232844721149499228587428116634018340299534801183899 : Int) * 49112377086446906474034778355157774685522028461757563991034672385499003608225261310538060914523105709302250611148775957458951027459470292019053894230343680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P07LogY) * q11EdgeS004G007082P07LogP6) / ((1 : Rat) - (q11EdgeS004G007082P07LogY ^ 2))))) + ((q11EdgeS004G007082P07LogUp - q11EdgeS004G007082P07LogDown) / q11EdgeS004G007082P07LogDown)) + ((q11EdgeS004G007082P07LogK : Rat) * L2.hi)) = N3.frac (2030853702032050180508413891313317037520061220610590641610107150723836816373387038924191352252577249303496584529990585232844721149499228587428116634018340299534801183899) (4683721264500322959331014476314332455208018156219250105956523169088268624136472827009016124203024455003953038325193019624610045190760640336900128768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4683721264500322959331014476314332455208018156219250105956523169088268624136472827009016124203024455003953038325193019624610045190760640336900128768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (476746401746 : Int) * 4683721264500322959331014476314332455208018156219250105956523169088268624136472827009016124203024455003953038325193019624610045190760640336900128768000000000000000000000 ≤ (2030853701974067451903696721341040072256504850547839067239176577449208988688824665153504193019875223411837540968826988630566371721219705304498022190785756272051904961381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 668391066282725150826705411185931724929338706230890609559507098726832806534779464237373120383863870400244015565073766902985614095640535655356478230991519649673726918656 rfl
  have hInt115 : (2030853701974067451903696721341040072256504850547839067239176577449208988688824665153504193019875223411837540968826988630566371721219705304498022190785756272051904961381 : Int) * 1099511627776 < ((476746401746 : Int)+1) * 4683721264500322959331014476314332455208018156219250105956523169088268624136472827009016124203024455003953038325193019624610045190760640336900128768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4015330198217597808504309065128400730278679449988359496397016070361435817601693362771643003819160584603709022760119252721624431095120104681543650537008480350326273081343 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P07LogY) * q11EdgeS004G007082P07LogP6) / ((1 : Rat) - (q11EdgeS004G007082P07LogY ^ 2))))) + ((q11EdgeS004G007082P07LogK : Rat) * L2.lo))) = N3.frac (476746401746) 1099511627776 := root129_rdn_cert (476746401746 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4683721264500322959331014476314332455208018156219250105956523169088268624136472827009016124203024455003953038325193019624610045190760640336900128768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((476746401760 : Int)-1) * 4683721264500322959331014476314332455208018156219250105956523169088268624136472827009016124203024455003953038325193019624610045190760640336900128768000000000000000000000 < (2030853702032050180508413891313317037520061220610590641610107150723836816373387038924191352252577249303496584529990585232844721149499228587428116634018340299534801183899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3532698938845139507837832089141883105654921477469237069195591398619353343571398115129675164655478762475132434143255361913192638559511747371725695667408665269321412378623 rfl
  have hInt119 : (2030853702032050180508413891313317037520061220610590641610107150723836816373387038924191352252577249303496584529990585232844721149499228587428116634018340299534801183899 : Int) * 1099511627776 ≤ (476746401760 : Int) * 4683721264500322959331014476314332455208018156219250105956523169088268624136472827009016124203024455003953038325193019624610045190760640336900128768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1151022325655183451493182387172449349553096678750013036760931770468915280565074711879340959547545692528820604181937657711417406631248892965174433100591334730678587621376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P07LogY) * q11EdgeS004G007082P07LogP6) / ((1 : Rat) - (q11EdgeS004G007082P07LogY ^ 2))))) + ((q11EdgeS004G007082P07LogUp - q11EdgeS004G007082P07LogDown) / q11EdgeS004G007082P07LogDown)) + ((q11EdgeS004G007082P07LogK : Rat) * L2.hi))) = N3.frac (476746401760) 1099511627776 := root129_rup_cert (476746401760 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G007082P07LogPositive.lo = N3.frac (238373200873) (549755813888) := rfl
  have hBridge122 : q11EdgeS004G007082P07LogPositive.hi = N3.frac (14898325055) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (476746401746 : Int) * 549755813888 = (238373200873 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS004G007082P07LogY) * q11EdgeS004G007082P07LogP6) / ((1 : Rat) - (q11EdgeS004G007082P07LogY ^ 2))))) + ((q11EdgeS004G007082P07LogK : Rat) * L2.lo))) = q11EdgeS004G007082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (476746401760 : Int) * 34359738368 = (14898325055 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G007082P07LogY * q11EdgeS004G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS004G007082P07LogY) * q11EdgeS004G007082P07LogP6) / ((1 : Rat) - (q11EdgeS004G007082P07LogY ^ 2))))) + ((q11EdgeS004G007082P07LogUp - q11EdgeS004G007082P07LogDown) / q11EdgeS004G007082P07LogDown)) + ((q11EdgeS004G007082P07LogK : Rat) * L2.hi))) = q11EdgeS004G007082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G007082P07LogValue : QI := ⟨((238373200873 : Rat) / 549755813888), ((14898325055 : Rat) / 34359738368)⟩
theorem q11EdgeS004G007082P07LogValue_exact : logI q11EdgeS004G007082P07LogArgument = q11EdgeS004G007082P07LogValue := by
  refine q11LogI082_exact q11EdgeS004G007082P07LogArgument q11EdgeS004G007082P07LogK q11EdgeS004G007082P07LogPositive q11EdgeS004G007082P07LogValue q11EdgeS004G007082P07LogK_exact q11EdgeS004G007082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P07LogArgument = N3.frac (1145624102016651829619805011356916054729) (742562103512873419601936940831750390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (742562103512873419601936940831750390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 742562103512873419601936940831750390624 rfl
  have hInt7 : (0 : Int) * 742562103512873419601936940831750390625 < (1145624102016651829619805011356916054729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1145624102016651829619805011356916054728 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G007082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P07LogPositive.lo = N3.frac (238373200873) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G007082P07LogPositive.hi = N3.frac (14898325055) (34359738368) := rfl
  have hBridge11 : q11EdgeS004G007082P07LogValue.lo = N3.frac (238373200873) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G007082P07LogValue.hi = N3.frac (14898325055) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (238373200873 : Int) * 549755813888 = (238373200873 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G007082P07LogPositive.lo = q11EdgeS004G007082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14898325055 : Int) * 34359738368 = (14898325055 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS004G007082P07LogPositive.hi = q11EdgeS004G007082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G007082P07AtanMagnitude : Rat := ((29165809277072501027 : Rat) / 17174972233750000000)
def q11EdgeS004G007082P07AtanReduced : Rat := ((17174972233750000000 : Rat) / 29165809277072501027)
def q11EdgeS004G007082P07AtanRatio : Rat := ((5184135190427498973 : Rat) / 75506590787895002054)
def q11EdgeS004G007082P07AtanDown : Rat := ((4718145183 : Rat) / 68719476736)
def q11EdgeS004G007082P07AtanUp : Rat := ((75490322929 : Rat) / 1099511627776)
def q11EdgeS004G007082P07AtanIndex : Nat := 2
theorem q11EdgeS004G007082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G007082P07AtanArgument = q11EdgeS004G007082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS004G007082P07AtanArgument = N3.frac (29165809277072501027) (17174972233750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17174972233750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17174972233749999999 rfl
  have hInt5 : (0 : Int) * 17174972233750000000 ≤ (29165809277072501027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29165809277072501027 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G007082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G007082P07AtanMagnitude = N3.frac (29165809277072501027) (17174972233750000000) := rfl
  have hInt8 : (17174972233750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17174972233750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29165809277072501027 : Int) * 17174972233750000000 = (29165809277072501027 : Int) * 17174972233750000000 := rfl
  have hBridge11 : q11EdgeS004G007082P07AtanArgument = q11EdgeS004G007082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G007082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS004G007082P07AtanMagnitude = q11EdgeS004G007082P07AtanReduced := by
  have hBridge1 : q11EdgeS004G007082P07AtanMagnitude = N3.frac (29165809277072501027) (17174972233750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17174972233750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17174972233749999999 rfl
  have hInt5 : (1 : Int) * 17174972233750000000 < (29165809277072501027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11990837043322501026 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G007082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17174972233750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29165809277072501027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29165809277072501027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 17174972233750000000 * (29165809277072501027 : Int) = (17174972233750000000 : Int) * 1 * (29165809277072501027 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G007082P07AtanMagnitude) = N3.frac (17174972233750000000) (29165809277072501027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G007082P07AtanReduced = N3.frac (17174972233750000000) (29165809277072501027) := rfl
  have hInt14 : (29165809277072501027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29165809277072501027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17174972233750000000 : Int) * 29165809277072501027 = (17174972233750000000 : Int) * 29165809277072501027 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G007082P07AtanMagnitude) = q11EdgeS004G007082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G007082P07AtanIndex_exact : atIdx q11EdgeS004G007082P07AtanReduced = q11EdgeS004G007082P07AtanIndex := by
  have hBridge1 : q11EdgeS004G007082P07AtanReduced = N3.frac (17174972233750000000) (29165809277072501027) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (29165809277072501027 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29165809277072501026 rfl
  have hInt12 : (1 : Int) * 29165809277072501027 ≤ (17174972233750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108233968592927498973 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (29165809277072501027 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29165809277072501026 rfl
  have hInt24 : (3 : Int) * 29165809277072501027 ≤ (17174972233750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49902350038782496919 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G007082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (29165809277072501027 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29165809277072501026 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (17174972233750000000 : Int) * 8 < (5 : Int) * 29165809277072501027 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8429268515362505134 rfl
  have hBridge37 : q11EdgeS004G007082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G007082P07AtanIndex]
theorem q11EdgeS004G007082P07AtanRatio_exact : (q11EdgeS004G007082P07AtanReduced - (q11EdgeS004G007082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS004G007082P07AtanReduced * ((q11EdgeS004G007082P07AtanIndex : Rat) / 4)) = q11EdgeS004G007082P07AtanRatio := by
  have hBridge1 : q11EdgeS004G007082P07AtanReduced = N3.frac (17174972233750000000) (29165809277072501027) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G007082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G007082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G007082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G007082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29165809277072501027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58331618554145002054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((17174972233750000000 : Int) * 2 - (1 : Int) * 29165809277072501027) * (58331618554145002054 : Int) = (5184135190427498973 : Int) * 29165809277072501027 * 2 := rfl
  have hBridge16 : (q11EdgeS004G007082P07AtanReduced - ((q11EdgeS004G007082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (5184135190427498973) (58331618554145002054) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29165809277072501027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29165809277072501027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17174972233750000000 : Int) * (1 : Int) * (29165809277072501027 : Int) = (8587486116875000000 : Int) * 29165809277072501027 * 2 := rfl
  have hBridge22 : (q11EdgeS004G007082P07AtanReduced * ((q11EdgeS004G007082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (8587486116875000000) (29165809277072501027) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (29165809277072501027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29165809277072501027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 29165809277072501027 + (8587486116875000000 : Int) * 1) * (29165809277072501027 : Int) = (37753295393947501027 : Int) * 1 * 29165809277072501027 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G007082P07AtanReduced * ((q11EdgeS004G007082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (37753295393947501027) (29165809277072501027) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58331618554145002054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29165809277072501027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (75506590787895002054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37753295393947501027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5184135190427498973 : Int) * 29165809277072501027 * (75506590787895002054 : Int) = (5184135190427498973 : Int) * 58331618554145002054 * (37753295393947501027 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P07AtanReduced - ((q11EdgeS004G007082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P07AtanReduced * ((q11EdgeS004G007082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5184135190427498973) (75506590787895002054) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G007082P07AtanRatio = N3.frac (5184135190427498973) (75506590787895002054) := rfl
  have hInt35 : (75506590787895002054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (75506590787895002054 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5184135190427498973 : Int) * 75506590787895002054 = (5184135190427498973 : Int) * 75506590787895002054 := rfl
  have hBridge38 : ((q11EdgeS004G007082P07AtanReduced - ((q11EdgeS004G007082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G007082P07AtanReduced * ((q11EdgeS004G007082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G007082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G007082P07AtanDown_exact : rdn q11EdgeS004G007082P07AtanRatio = q11EdgeS004G007082P07AtanDown := by
  have hBridge1 : q11EdgeS004G007082P07AtanRatio = N3.frac (5184135190427498973) (75506590787895002054) := rfl
  have hInt2 : 0 < (75506590787895002054 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (75490322928 : Int) * 75506590787895002054 ≤ (5184135190427498973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67239470702114979936 rfl
  have hInt4 : (5184135190427498973 : Int) * 1099511627776 < ((75490322928 : Int)+1) * 75506590787895002054 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8267120085780022117 rfl
  have hBridge5 : (rdn q11EdgeS004G007082P07AtanRatio) = N3.frac (75490322928) 1099511627776 := root129_rdn_cert (75490322928 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75490322928 : Int) * 68719476736 = (4718145183 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G007082P07AtanRatio) = q11EdgeS004G007082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G007082P07AtanUp_exact : rup q11EdgeS004G007082P07AtanRatio = q11EdgeS004G007082P07AtanUp := by
  have hBridge1 : q11EdgeS004G007082P07AtanRatio = N3.frac (5184135190427498973) (75506590787895002054) := rfl
  have hInt2 : 0 < (75506590787895002054 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((75490322929 : Int)-1) * 75506590787895002054 < (5184135190427498973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67239470702114979935 rfl
  have hInt4 : (5184135190427498973 : Int) * 1099511627776 ≤ (75490322929 : Int) * 75506590787895002054 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8267120085780022118 rfl
  have hBridge5 : (rup q11EdgeS004G007082P07AtanRatio) = N3.frac (75490322929) 1099511627776 := root129_rup_cert (75490322929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G007082P07AtanUp = N3.frac (75490322929) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75490322929 : Int) * 1099511627776 = (75490322929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G007082P07AtanRatio) = q11EdgeS004G007082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G007082P07AtanH0 : Rat := ((902772138958561120121859142078359382299131193503486859820591764676103436868208606248952226350748658142488035997 : Rat) / (385 * 2 ^ 360))
def q11EdgeS004G007082P07AtanH1 : Rat := ((190929718915571570273860476681669487652277553883215583124256097684507949213612832517092201 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS004G007082P07AtanH2 : Rat := ((8081842280239511888965631252366638088839780203655089109707376405277 : Rat) / (385 * 2 ^ 216))
def q11EdgeS004G007082P07AtanH3 : Rat := ((244412270941688863675919678523253825090899591 : Rat) / (77 * 2 ^ 144))
def q11EdgeS004G007082P07AtanH4 : Rat := ((51745683265855302419255 : Rat) / (99 * 2 ^ 72))
def q11EdgeS004G007082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G007082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G007082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G007082P07AtanP1 : Rat := ((22260893967866103489 : Rat) / (1 * 2 ^ 72))
def q11EdgeS004G007082P07AtanP2 : Rat := ((495547400248577472955905636979657973121 : Rat) / (1 * 2 ^ 144))
def q11EdgeS004G007082P07AtanP3 : Rat := ((11031328132985287900376397867875673290915566253553766319169 : Rat) / (1 * 2 ^ 216))
def q11EdgeS004G007082P07AtanP4 : Rat := ((245567225893123840905529466162370721274424646375609912901130564211545958480641 : Rat) / (1 * 2 ^ 288))
def q11EdgeS004G007082P07AtanP5 : Rat := ((5466545977589853327927854409952009021670814884106148838739679794402764832593092211916779309056449 : Rat) / (1 * 2 ^ 360))
def q11EdgeS004G007082P07AtanP6 : Rat := ((121690200377592677692053534624071598234784886649800942252501659974318043062666368678888296109084983943759982776850561 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS004G007082P07AtanH6_exact : hsum (-q11EdgeS004G007082P07AtanDown ^ 2) 6 0 = q11EdgeS004G007082P07AtanH6 := by
  have hBridge1 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4718145183 : Int) * (4718145183 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07AtanDown ^ 2) = (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) := pow_two q11EdgeS004G007082P07AtanDown
  have hBridge8 : (q11EdgeS004G007082P07AtanDown ^ 2) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P07AtanDown ^ 2)) = N3.frac (-22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G007082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G007082P07AtanH5_exact : hsum (-q11EdgeS004G007082P07AtanDown ^ 2) 5 1 = q11EdgeS004G007082P07AtanH5 := by
  have hBridge1 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4718145183 : Int) * (4718145183 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07AtanDown ^ 2) = (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) := pow_two q11EdgeS004G007082P07AtanDown
  have hBridge8 : (q11EdgeS004G007082P07AtanDown ^ 2) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P07AtanDown ^ 2)) = N3.frac (-22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-22260893967866103489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH6)) = q11EdgeS004G007082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P07AtanDown ^ 2) 5 0 q11EdgeS004G007082P07AtanH6 q11EdgeS004G007082P07AtanH5 q11EdgeS004G007082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_71de61f310c82082 : q11EdgeS004G007082P07AtanH4 = N3.frac (51745683265855302419255) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanH4_exact : hsum (-q11EdgeS004G007082P07AtanDown ^ 2) 4 2 = q11EdgeS004G007082P07AtanH4 := by
  have hBridge1 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4718145183 : Int) * (4718145183 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07AtanDown ^ 2) = (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) := pow_two q11EdgeS004G007082P07AtanDown
  have hBridge8 : (q11EdgeS004G007082P07AtanDown ^ 2) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P07AtanDown ^ 2)) = N3.frac (-22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P07AtanH4 = N3.frac (51745683265855302419255) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_71de61f310c82082
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22260893967866103489 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-22260893967866103489 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH5) = N3.frac (-22260893967866103489) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-22260893967866103489 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51745683265855302419255 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH5)) = N3.frac (51745683265855302419255) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51745683265855302419255 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51745683265855302419255 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH5)) = q11EdgeS004G007082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P07AtanDown ^ 2) 4 1 q11EdgeS004G007082P07AtanH5 q11EdgeS004G007082P07AtanH4 q11EdgeS004G007082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_52ec6e1958469bb0 : q11EdgeS004G007082P07AtanH3 = N3.frac (244412270941688863675919678523253825090899591) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanH3_exact : hsum (-q11EdgeS004G007082P07AtanDown ^ 2) 3 3 = q11EdgeS004G007082P07AtanH3 := by
  have hBridge1 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4718145183 : Int) * (4718145183 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07AtanDown ^ 2) = (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) := pow_two q11EdgeS004G007082P07AtanDown
  have hBridge8 : (q11EdgeS004G007082P07AtanDown ^ 2) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P07AtanDown ^ 2)) = N3.frac (-22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P07AtanH3 = N3.frac (244412270941688863675919678523253825090899591) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_52ec6e1958469bb0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P07AtanH4 = N3.frac (51745683265855302419255) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_71de61f310c82082
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-22260893967866103489 : Int) * (51745683265855302419255 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-127989463163998697281888925125450210697855 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH4) = N3.frac (-127989463163998697281888925125450210697855) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-127989463163998697281888925125450210697855 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (244412270941688863675919678523253825090899591 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH4)) = N3.frac (244412270941688863675919678523253825090899591) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (244412270941688863675919678523253825090899591 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (244412270941688863675919678523253825090899591 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH4)) = q11EdgeS004G007082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P07AtanDown ^ 2) 3 2 q11EdgeS004G007082P07AtanH4 q11EdgeS004G007082P07AtanH3 q11EdgeS004G007082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0c8bdcfcb44c2402 : q11EdgeS004G007082P07AtanH2 = N3.frac (8081842280239511888965631252366638088839780203655089109707376405277) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanH2_exact : hsum (-q11EdgeS004G007082P07AtanDown ^ 2) 2 4 = q11EdgeS004G007082P07AtanH2 := by
  have hBridge1 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4718145183 : Int) * (4718145183 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07AtanDown ^ 2) = (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) := pow_two q11EdgeS004G007082P07AtanDown
  have hBridge8 : (q11EdgeS004G007082P07AtanDown ^ 2) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P07AtanDown ^ 2)) = N3.frac (-22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P07AtanH2 = N3.frac (8081842280239511888965631252366638088839780203655089109707376405277) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0c8bdcfcb44c2402
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P07AtanH3 = N3.frac (244412270941688863675919678523253825090899591) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_52ec6e1958469bb0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-22260893967866103489 : Int) * (244412270941688863675919678523253825090899591 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-5440835647878297354811375855197039943028428437438491374913772999 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH3) = N3.frac (-5440835647878297354811375855197039943028428437438491374913772999) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-5440835647878297354811375855197039943028428437438491374913772999 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8081842280239511888965631252366638088839780203655089109707376405277 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH3)) = N3.frac (8081842280239511888965631252366638088839780203655089109707376405277) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8081842280239511888965631252366638088839780203655089109707376405277 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8081842280239511888965631252366638088839780203655089109707376405277 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH3)) = q11EdgeS004G007082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P07AtanDown ^ 2) 2 3 q11EdgeS004G007082P07AtanH3 q11EdgeS004G007082P07AtanH2 q11EdgeS004G007082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2eba827ada46a57e : q11EdgeS004G007082P07AtanH1 = N3.frac (190929718915571570273860476681669487652277553883215583124256097684507949213612832517092201) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanH1_exact : hsum (-q11EdgeS004G007082P07AtanDown ^ 2) 1 5 = q11EdgeS004G007082P07AtanH1 := by
  have hBridge1 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4718145183 : Int) * (4718145183 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07AtanDown ^ 2) = (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) := pow_two q11EdgeS004G007082P07AtanDown
  have hBridge8 : (q11EdgeS004G007082P07AtanDown ^ 2) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P07AtanDown ^ 2)) = N3.frac (-22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P07AtanH1 = N3.frac (190929718915571570273860476681669487652277553883215583124256097684507949213612832517092201) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_2eba827ada46a57e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P07AtanH2 = N3.frac (8081842280239511888965631252366638088839780203655089109707376405277) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0c8bdcfcb44c2402
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-22260893967866103489 : Int) * (8081842280239511888965631252366638088839780203655089109707376405277 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-179909034065428985320562951618845262132688057921096030107511139786152378737505687711453 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH2) = N3.frac (-179909034065428985320562951618845262132688057921096030107511139786152378737505687711453) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-179909034065428985320562951618845262132688057921096030107511139786152378737505687711453 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (190929718915571570273860476681669487652277553883215583124256097684507949213612832517092201 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH2)) = N3.frac (190929718915571570273860476681669487652277553883215583124256097684507949213612832517092201) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (190929718915571570273860476681669487652277553883215583124256097684507949213612832517092201 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (190929718915571570273860476681669487652277553883215583124256097684507949213612832517092201 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH2)) = q11EdgeS004G007082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P07AtanDown ^ 2) 1 4 q11EdgeS004G007082P07AtanH2 q11EdgeS004G007082P07AtanH1 q11EdgeS004G007082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f8d0c424e8a0de43 : q11EdgeS004G007082P07AtanH0 = N3.frac (902772138958561120121859142078359382299131193503486859820591764676103436868208606248952226350748658142488035997) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanH0_exact : hsum (-q11EdgeS004G007082P07AtanDown ^ 2) 0 6 = q11EdgeS004G007082P07AtanH0 := by
  have hBridge1 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4718145183 : Int) * (4718145183 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G007082P07AtanDown ^ 2) = (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) := pow_two q11EdgeS004G007082P07AtanDown
  have hBridge8 : (q11EdgeS004G007082P07AtanDown ^ 2) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G007082P07AtanDown ^ 2)) = N3.frac (-22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G007082P07AtanH0 = N3.frac (902772138958561120121859142078359382299131193503486859820591764676103436868208606248952226350748658142488035997) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f8d0c424e8a0de43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G007082P07AtanH1 = N3.frac (190929718915571570273860476681669487652277553883215583124256097684507949213612832517092201) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_2eba827ada46a57e
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-22260893967866103489 : Int) * (190929718915571570273860476681669487652277553883215583124256097684507949213612832517092201 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-1416755409364672615590887685535373240506587826216290401715259363797037800915644484571888027387292524806929763 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH1) = N3.frac (-1416755409364672615590887685535373240506587826216290401715259363797037800915644484571888027387292524806929763) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-1416755409364672615590887685535373240506587826216290401715259363797037800915644484571888027387292524806929763 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (902772138958561120121859142078359382299131193503486859820591764676103436868208606248952226350748658142488035997 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH1)) = N3.frac (902772138958561120121859142078359382299131193503486859820591764676103436868208606248952226350748658142488035997) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (902772138958561120121859142078359382299131193503486859820591764676103436868208606248952226350748658142488035997 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (902772138958561120121859142078359382299131193503486859820591764676103436868208606248952226350748658142488035997 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G007082P07AtanDown ^ 2)) * q11EdgeS004G007082P07AtanH1)) = q11EdgeS004G007082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G007082P07AtanDown ^ 2) 0 5 q11EdgeS004G007082P07AtanH1 q11EdgeS004G007082P07AtanH0 q11EdgeS004G007082P07AtanH1_exact hBridge33
theorem q11EdgeS004G007082P07AtanP0_exact : (q11EdgeS004G007082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G007082P07AtanP0 := by
  have hBridge1 : q11EdgeS004G007082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G007082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7c42d76f1cb87c5f : q11EdgeS004G007082P07AtanP1 = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanP1_exact : (q11EdgeS004G007082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G007082P07AtanP1 := by
  have hBridge1 : q11EdgeS004G007082P07AtanP1 = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_7c42d76f1cb87c5f
  have hBridge2 : q11EdgeS004G007082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4718145183 : Int) * (4718145183 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P07AtanDown ^ 2) = (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) := pow_two q11EdgeS004G007082P07AtanDown
  have hBridge10 : (q11EdgeS004G007082P07AtanDown ^ 2) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (22260893967866103489 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P07AtanP0 * (q11EdgeS004G007082P07AtanDown ^ 2)) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22260893967866103489 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (22260893967866103489 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P07AtanP0 * (q11EdgeS004G007082P07AtanDown ^ 2)) = q11EdgeS004G007082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P07AtanDown ^ 2) 0 q11EdgeS004G007082P07AtanP0 q11EdgeS004G007082P07AtanP1 q11EdgeS004G007082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b21643a02ca9de4e : q11EdgeS004G007082P07AtanP2 = N3.frac (495547400248577472955905636979657973121) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanP2_exact : (q11EdgeS004G007082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G007082P07AtanP2 := by
  have hBridge1 : q11EdgeS004G007082P07AtanP2 = N3.frac (495547400248577472955905636979657973121) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b21643a02ca9de4e
  have hBridge2 : q11EdgeS004G007082P07AtanP1 = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_7c42d76f1cb87c5f
  have hBridge3 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4718145183 : Int) * (4718145183 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P07AtanDown ^ 2) = (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) := pow_two q11EdgeS004G007082P07AtanDown
  have hBridge10 : (q11EdgeS004G007082P07AtanDown ^ 2) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22260893967866103489 : Int) * (22260893967866103489 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (495547400248577472955905636979657973121 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P07AtanP1 * (q11EdgeS004G007082P07AtanDown ^ 2)) = N3.frac (495547400248577472955905636979657973121) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (495547400248577472955905636979657973121 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (495547400248577472955905636979657973121 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P07AtanP1 * (q11EdgeS004G007082P07AtanDown ^ 2)) = q11EdgeS004G007082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P07AtanDown ^ 2) 1 q11EdgeS004G007082P07AtanP1 q11EdgeS004G007082P07AtanP2 q11EdgeS004G007082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b6f4c99bedce35bf : q11EdgeS004G007082P07AtanP3 = N3.frac (11031328132985287900376397867875673290915566253553766319169) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanP3_exact : (q11EdgeS004G007082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G007082P07AtanP3 := by
  have hBridge1 : q11EdgeS004G007082P07AtanP3 = N3.frac (11031328132985287900376397867875673290915566253553766319169) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b6f4c99bedce35bf
  have hBridge2 : q11EdgeS004G007082P07AtanP2 = N3.frac (495547400248577472955905636979657973121) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b21643a02ca9de4e
  have hBridge3 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4718145183 : Int) * (4718145183 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P07AtanDown ^ 2) = (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) := pow_two q11EdgeS004G007082P07AtanDown
  have hBridge10 : (q11EdgeS004G007082P07AtanDown ^ 2) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (495547400248577472955905636979657973121 : Int) * (22260893967866103489 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (11031328132985287900376397867875673290915566253553766319169 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P07AtanP2 * (q11EdgeS004G007082P07AtanDown ^ 2)) = N3.frac (11031328132985287900376397867875673290915566253553766319169) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11031328132985287900376397867875673290915566253553766319169 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (11031328132985287900376397867875673290915566253553766319169 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P07AtanP2 * (q11EdgeS004G007082P07AtanDown ^ 2)) = q11EdgeS004G007082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P07AtanDown ^ 2) 2 q11EdgeS004G007082P07AtanP2 q11EdgeS004G007082P07AtanP3 q11EdgeS004G007082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fc4331f1e7b8b6ac : q11EdgeS004G007082P07AtanP4 = N3.frac (245567225893123840905529466162370721274424646375609912901130564211545958480641) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanP4_exact : (q11EdgeS004G007082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G007082P07AtanP4 := by
  have hBridge1 : q11EdgeS004G007082P07AtanP4 = N3.frac (245567225893123840905529466162370721274424646375609912901130564211545958480641) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fc4331f1e7b8b6ac
  have hBridge2 : q11EdgeS004G007082P07AtanP3 = N3.frac (11031328132985287900376397867875673290915566253553766319169) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_b6f4c99bedce35bf
  have hBridge3 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4718145183 : Int) * (4718145183 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P07AtanDown ^ 2) = (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) := pow_two q11EdgeS004G007082P07AtanDown
  have hBridge10 : (q11EdgeS004G007082P07AtanDown ^ 2) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11031328132985287900376397867875673290915566253553766319169 : Int) * (22260893967866103489 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (245567225893123840905529466162370721274424646375609912901130564211545958480641 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P07AtanP3 * (q11EdgeS004G007082P07AtanDown ^ 2)) = N3.frac (245567225893123840905529466162370721274424646375609912901130564211545958480641) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (245567225893123840905529466162370721274424646375609912901130564211545958480641 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (245567225893123840905529466162370721274424646375609912901130564211545958480641 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P07AtanP3 * (q11EdgeS004G007082P07AtanDown ^ 2)) = q11EdgeS004G007082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P07AtanDown ^ 2) 3 q11EdgeS004G007082P07AtanP3 q11EdgeS004G007082P07AtanP4 q11EdgeS004G007082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aeacae237aebadf9 : q11EdgeS004G007082P07AtanP5 = N3.frac (5466545977589853327927854409952009021670814884106148838739679794402764832593092211916779309056449) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanP5_exact : (q11EdgeS004G007082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G007082P07AtanP5 := by
  have hBridge1 : q11EdgeS004G007082P07AtanP5 = N3.frac (5466545977589853327927854409952009021670814884106148838739679794402764832593092211916779309056449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_aeacae237aebadf9
  have hBridge2 : q11EdgeS004G007082P07AtanP4 = N3.frac (245567225893123840905529466162370721274424646375609912901130564211545958480641) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_fc4331f1e7b8b6ac
  have hBridge3 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4718145183 : Int) * (4718145183 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P07AtanDown ^ 2) = (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) := pow_two q11EdgeS004G007082P07AtanDown
  have hBridge10 : (q11EdgeS004G007082P07AtanDown ^ 2) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (245567225893123840905529466162370721274424646375609912901130564211545958480641 : Int) * (22260893967866103489 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (5466545977589853327927854409952009021670814884106148838739679794402764832593092211916779309056449 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P07AtanP4 * (q11EdgeS004G007082P07AtanDown ^ 2)) = N3.frac (5466545977589853327927854409952009021670814884106148838739679794402764832593092211916779309056449) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5466545977589853327927854409952009021670814884106148838739679794402764832593092211916779309056449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (5466545977589853327927854409952009021670814884106148838739679794402764832593092211916779309056449 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P07AtanP4 * (q11EdgeS004G007082P07AtanDown ^ 2)) = q11EdgeS004G007082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P07AtanDown ^ 2) 4 q11EdgeS004G007082P07AtanP4 q11EdgeS004G007082P07AtanP5 q11EdgeS004G007082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_86cd2151a1a6269e : q11EdgeS004G007082P07AtanP6 = N3.frac (121690200377592677692053534624071598234784886649800942252501659974318043062666368678888296109084983943759982776850561) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanP6_exact : (q11EdgeS004G007082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G007082P07AtanP6 := by
  have hBridge1 : q11EdgeS004G007082P07AtanP6 = N3.frac (121690200377592677692053534624071598234784886649800942252501659974318043062666368678888296109084983943759982776850561) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_86cd2151a1a6269e
  have hBridge2 : q11EdgeS004G007082P07AtanP5 = N3.frac (5466545977589853327927854409952009021670814884106148838739679794402764832593092211916779309056449) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_aeacae237aebadf9
  have hBridge3 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4718145183 : Int) * (4718145183 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22260893967866103489 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G007082P07AtanDown ^ 2) = (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanDown) := pow_two q11EdgeS004G007082P07AtanDown
  have hBridge10 : (q11EdgeS004G007082P07AtanDown ^ 2) = N3.frac (22260893967866103489) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5466545977589853327927854409952009021670814884106148838739679794402764832593092211916779309056449 : Int) * (22260893967866103489 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (121690200377592677692053534624071598234784886649800942252501659974318043062666368678888296109084983943759982776850561 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G007082P07AtanP5 * (q11EdgeS004G007082P07AtanDown ^ 2)) = N3.frac (121690200377592677692053534624071598234784886649800942252501659974318043062666368678888296109084983943759982776850561) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (121690200377592677692053534624071598234784886649800942252501659974318043062666368678888296109084983943759982776850561 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (121690200377592677692053534624071598234784886649800942252501659974318043062666368678888296109084983943759982776850561 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G007082P07AtanP5 * (q11EdgeS004G007082P07AtanDown ^ 2)) = q11EdgeS004G007082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G007082P07AtanDown ^ 2) 5 q11EdgeS004G007082P07AtanP5 q11EdgeS004G007082P07AtanP6 q11EdgeS004G007082P07AtanP5_exact hBridge19
def q11EdgeS004G007082P07AtanSeries : QI := ⟨((261488436422943755417508722795825703197892092830963760112185107376514844288828500555750599255594426516952845381320760362776807132315827395095393 : Rat) / (5005 * 2 ^ 468)), ((261488436426413500469342594368501703347936285123976437095193408594876076940517610113227899617961973659734473289273960665791611357104316918273183 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS004G007082P07AtanShifted : QI := ⟨((193604497428130562369220573118484593377788003517805670620037868782168309237550193985938876452513607169147626695159619186578033064675644216426407276148465148817 : Rat) / (477313995361328125 * 2 ^ 468)), ((38720899485692292608725103898899131706483766367046059166299088962860257136543730537458255840569524084638513850393147882160131416948892831836629646721369700579 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS004G007082P07AtanPositive : QI := ⟨((75564831903720078808221808660421971489641454669235726302560045378876316851498796056921024228541121980371385492287905873860969352392783407559156611369856730909 : Rat) / (95462799072265625 * 2 ^ 468)), ((377824159518931294717332903585670678846437784492842988071477790431634574148516868209407073711543401459025663122656842916343278992352418090831194354883275185263 : Rat) / (477313995361328125 * 2 ^ 468))⟩
def q11EdgeS004G007082P07AtanValue : QI := ⟨((142743856279 : Rat) / 137438953472), ((570975425117 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e2c29550cd98de5a : q11EdgeS004G007082P07AtanSeries.lo = N3.frac (261488436422943755417508722795825703197892092830963760112185107376514844288828500555750599255594426516952845381320760362776807132315827395095393) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca4c422976053e76 : q11EdgeS004G007082P07AtanSeries.hi = N3.frac (261488436426413500469342594368501703347936285123976437095193408594876076940517610113227899617961973659734473289273960665791611357104316918273183) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanSeries_exact : atser q11EdgeS004G007082P07AtanRatio = q11EdgeS004G007082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G007082P07AtanRatio q11EdgeS004G007082P07AtanDown q11EdgeS004G007082P07AtanUp q11EdgeS004G007082P07AtanH0 q11EdgeS004G007082P07AtanP6 q11EdgeS004G007082P07AtanSeries
    q11EdgeS004G007082P07AtanDown_exact q11EdgeS004G007082P07AtanUp_exact q11EdgeS004G007082P07AtanH0_exact q11EdgeS004G007082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P07AtanDown = N3.frac (4718145183) (68719476736) := rfl
  have hBridge5 : q11EdgeS004G007082P07AtanUp = N3.frac (75490322929) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G007082P07AtanH0 = N3.frac (902772138958561120121859142078359382299131193503486859820591764676103436868208606248952226350748658142488035997) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_f8d0c424e8a0de43
  have hBridge7 : q11EdgeS004G007082P07AtanP6 = N3.frac (121690200377592677692053534624071598234784886649800942252501659974318043062666368678888296109084983943759982776850561) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_86cd2151a1a6269e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (4718145183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4718145183 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G007082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4718145183 : Int) * (902772138958561120121859142078359382299131193503486859820591764676103436868208606248952226350748658142488035997 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (4259410018773941785514034084201523928137501305713517421366321278716026985869483041412637645553910449858693654674376152451 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanH0) = N3.frac (4259410018773941785514034084201523928137501305713517421366321278716026985869483041412637645553910449858693654674376152451) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4718145183 : Int) * (121690200377592677692053534624071598234784886649800942252501659974318043062666368678888296109084983943759982776850561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (574152032729843673388833941764687127058561615987959323597501876707332578586105894518398888082156959531883505646760438292997663 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanP6) = N3.frac (574152032729843673388833941764687127058561615987959323597501876707332578586105894518398888082156959531883505646760438292997663) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (574152032729843673388833941764687127058561615987959323597501876707332578586105894518398888082156959531883505646760438292997663 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (574152032729843673388833941764687127058561615987959323597501876707332578586105894518398888082156959531883505646760438292997663 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanP6) / (13 : Rat)) = N3.frac (574152032729843673388833941764687127058561615987959323597501876707332578586105894518398888082156959531883505646760438292997663) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((4259410018773941785514034084201523928137501305713517421366321278716026985869483041412637645553910449858693654674376152451 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (574152032729843673388833941764687127058561615987959323597501876707332578586105894518398888082156959531883505646760438292997663 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (261488436422943755417508722795825703197892092830963760112185107376514844288828500555750599255594426516952845381320760362776807132315827395095393 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanH0) - ((q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanP6) / (13 : Rat))) = N3.frac (261488436422943755417508722795825703197892092830963760112185107376514844288828500555750599255594426516952845381320760362776807132315827395095393) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((4259410018773941785514034084201523928137501305713517421366321278716026985869483041412637645553910449858693654674376152451 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (574152032729843673388833941764687127058561615987959323597501876707332578586105894518398888082156959531883505646760438292997663 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (261488436422944197514573924775454212600027251640051595204629418105194014365273565201836110557133205684096668642179599913076155137853313003295903 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanH0) + ((q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanP6) / (13 : Rat))) = N3.frac (261488436422944197514573924775454212600027251640051595204629418105194014365273565201836110557133205684096668642179599913076155137853313003295903) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((75490322929 : Int) * 68719476736 - (4718145183 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS004G007082P07AtanUp - q11EdgeS004G007082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((261488436422944197514573924775454212600027251640051595204629418105194014365273565201836110557133205684096668642179599913076155137853313003295903 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (261488436426413500469342594368501703347936285123976437095193408594876076940517610113227899617961973659734473289273960665791611357104316918273183 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanH0) + ((q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P07AtanUp - q11EdgeS004G007082P07AtanDown)) = N3.frac (261488436426413500469342594368501703347936285123976437095193408594876076940517610113227899617961973659734473289273960665791611357104316918273183) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G007082P07AtanSeries.lo = N3.frac (261488436422943755417508722795825703197892092830963760112185107376514844288828500555750599255594426516952845381320760362776807132315827395095393) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e2c29550cd98de5a
  have hBridge52 : q11EdgeS004G007082P07AtanSeries.hi = N3.frac (261488436426413500469342594368501703347936285123976437095193408594876076940517610113227899617961973659734473289273960665791611357104316918273183) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ca4c422976053e76
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (261488436422943755417508722795825703197892092830963760112185107376514844288828500555750599255594426516952845381320760362776807132315827395095393 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (261488436422943755417508722795825703197892092830963760112185107376514844288828500555750599255594426516952845381320760362776807132315827395095393 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanH0) - ((q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanP6) / (13 : Rat))) = q11EdgeS004G007082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (261488436426413500469342594368501703347936285123976437095193408594876076940517610113227899617961973659734473289273960665791611357104316918273183 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (261488436426413500469342594368501703347936285123976437095193408594876076940517610113227899617961973659734473289273960665791611357104316918273183 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanH0) + ((q11EdgeS004G007082P07AtanDown * q11EdgeS004G007082P07AtanP6) / (13 : Rat))) + (q11EdgeS004G007082P07AtanUp - q11EdgeS004G007082P07AtanDown)) = q11EdgeS004G007082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c3ece72998a7d15f : q11EdgeS004G007082P07AtanShifted.lo = N3.frac (193604497428130562369220573118484593377788003517805670620037868782168309237550193985938876452513607169147626695159619186578033064675644216426407276148465148817) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5eec5d534883fa20 : q11EdgeS004G007082P07AtanShifted.hi = N3.frac (38720899485692292608725103898899131706483766367046059166299088962860257136543730537458255840569524084638513850393147882160131416948892831836629646721369700579) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanShifted_exact : atanS q11EdgeS004G007082P07AtanReduced = q11EdgeS004G007082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G007082P07AtanReduced q11EdgeS004G007082P07AtanRatio q11EdgeS004G007082P07AtanIndex q11EdgeS004G007082P07AtanSeries q11EdgeS004G007082P07AtanShifted
    q11EdgeS004G007082P07AtanIndex_exact q11EdgeS004G007082P07AtanRatio_exact q11EdgeS004G007082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G007082P07AtanSeries.lo = N3.frac (261488436422943755417508722795825703197892092830963760112185107376514844288828500555750599255594426516952845381320760362776807132315827395095393) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e2c29550cd98de5a
  have hBridge9 : q11EdgeS004G007082P07AtanSeries.hi = N3.frac (261488436426413500469342594368501703347936285123976437095193408594876076940517610113227899617961973659734473289273960665791611357104316918273183) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ca4c422976053e76
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (261488436422943755417508722795825703197892092830963760112185107376514844288828500555750599255594426516952845381320760362776807132315827395095393 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (193604497428130562369220573118484593377788003517805670620037868782168309237550193985938876452513607169147626695159619186578033064675644216426407276148465148817 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G007082P07AtanSeries.lo) = N3.frac (193604497428130562369220573118484593377788003517805670620037868782168309237550193985938876452513607169147626695159619186578033064675644216426407276148465148817) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (261488436426413500469342594368501703347936285123976437095193408594876076940517610113227899617961973659734473289273960665791611357104316918273183 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (38720899485692292608725103898899131706483766367046059166299088962860257136543730537458255840569524084638513850393147882160131416948892831836629646721369700579 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G007082P07AtanSeries.hi) = N3.frac (38720899485692292608725103898899131706483766367046059166299088962860257136543730537458255840569524084638513850393147882160131416948892831836629646721369700579) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G007082P07AtanShifted.lo = N3.frac (193604497428130562369220573118484593377788003517805670620037868782168309237550193985938876452513607169147626695159619186578033064675644216426407276148465148817) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c3ece72998a7d15f
  have hBridge21 : q11EdgeS004G007082P07AtanShifted.hi = N3.frac (38720899485692292608725103898899131706483766367046059166299088962860257136543730537458255840569524084638513850393147882160131416948892831836629646721369700579) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5eec5d534883fa20
  have hInt22 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (193604497428130562369220573118484593377788003517805670620037868782168309237550193985938876452513607169147626695159619186578033064675644216426407276148465148817 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (193604497428130562369220573118484593377788003517805670620037868782168309237550193985938876452513607169147626695159619186578033064675644216426407276148465148817 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G007082P07AtanSeries.lo) = q11EdgeS004G007082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (38720899485692292608725103898899131706483766367046059166299088962860257136543730537458255840569524084638513850393147882160131416948892831836629646721369700579 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (38720899485692292608725103898899131706483766367046059166299088962860257136543730537458255840569524084638513850393147882160131416948892831836629646721369700579 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G007082P07AtanSeries.hi) = q11EdgeS004G007082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G007082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9c037dbf7f5b7d4e : q11EdgeS004G007082P07AtanPositive.lo = N3.frac (75564831903720078808221808660421971489641454669235726302560045378876316851498796056921024228541121980371385492287905873860969352392783407559156611369856730909) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d88a303d52f46e25 : q11EdgeS004G007082P07AtanPositive.hi = N3.frac (377824159518931294717332903585670678846437784492842988071477790431634574148516868209407073711543401459025663122656842916343278992352418090831194354883275185263) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G007082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G007082P07AtanPositive_exact : atanP q11EdgeS004G007082P07AtanMagnitude = q11EdgeS004G007082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G007082P07AtanMagnitude q11EdgeS004G007082P07AtanReduced q11EdgeS004G007082P07AtanShifted q11EdgeS004G007082P07AtanPositive
    q11EdgeS004G007082P07AtanReduced_exact q11EdgeS004G007082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P07AtanMagnitude = N3.frac (29165809277072501027) (17174972233750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17174972233750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17174972233749999999 rfl
  have hInt7 : (1 : Int) * 17174972233750000000 < (29165809277072501027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11990837043322501026 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G007082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G007082P07AtanShifted.lo = N3.frac (193604497428130562369220573118484593377788003517805670620037868782168309237550193985938876452513607169147626695159619186578033064675644216426407276148465148817) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c3ece72998a7d15f
  have hBridge24 : q11EdgeS004G007082P07AtanShifted.hi = N3.frac (38720899485692292608725103898899131706483766367046059166299088962860257136543730537458255840569524084638513850393147882160131416948892831836629646721369700579) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5eec5d534883fa20
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) - (38720899485692292608725103898899131706483766367046059166299088962860257136543730537458255840569524084638513850393147882160131416948892831836629646721369700579 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (75564831903720078808221808660421971489641454669235726302560045378876316851498796056921024228541121980371385492287905873860969352392783407559156611369856730909 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P07AtanShifted.hi) = N3.frac (75564831903720078808221808660421971489641454669235726302560045378876316851498796056921024228541121980371385492287905873860969352392783407559156611369856730909) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) - (193604497428130562369220573118484593377788003517805670620037868782168309237550193985938876452513607169147626695159619186578033064675644216426407276148465148817 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) = (377824159518931294717332903585670678846437784492842988071477790431634574148516868209407073711543401459025663122656842916343278992352418090831194354883275185263 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P07AtanShifted.lo) = N3.frac (377824159518931294717332903585670678846437784492842988071477790431634574148516868209407073711543401459025663122656842916343278992352418090831194354883275185263) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G007082P07AtanPositive.lo = N3.frac (75564831903720078808221808660421971489641454669235726302560045378876316851498796056921024228541121980371385492287905873860969352392783407559156611369856730909) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9c037dbf7f5b7d4e
  have hBridge46 : q11EdgeS004G007082P07AtanPositive.hi = N3.frac (377824159518931294717332903585670678846437784492842988071477790431634574148516868209407073711543401459025663122656842916343278992352418090831194354883275185263) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d88a303d52f46e25
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (75564831903720078808221808660421971489641454669235726302560045378876316851498796056921024228541121980371385492287905873860969352392783407559156611369856730909 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (75564831903720078808221808660421971489641454669235726302560045378876316851498796056921024228541121980371385492287905873860969352392783407559156611369856730909 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G007082P07AtanShifted.hi) = q11EdgeS004G007082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (377824159518931294717332903585670678846437784492842988071477790431634574148516868209407073711543401459025663122656842916343278992352418090831194354883275185263 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) = (377824159518931294717332903585670678846437784492842988071477790431634574148516868209407073711543401459025663122656842916343278992352418090831194354883275185263 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G007082P07AtanShifted.lo) = q11EdgeS004G007082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G007082P07AtanValue_exact : atanI q11EdgeS004G007082P07AtanArgument = q11EdgeS004G007082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G007082P07AtanArgument q11EdgeS004G007082P07AtanMagnitude q11EdgeS004G007082P07AtanPositive q11EdgeS004G007082P07AtanValue
    q11EdgeS004G007082P07AtanMagnitude_exact q11EdgeS004G007082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P07AtanArgument = N3.frac (29165809277072501027) (17174972233750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17174972233750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17174972233749999999 rfl
  have hInt7 : (0 : Int) * 17174972233750000000 ≤ (29165809277072501027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29165809277072501027 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G007082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G007082P07AtanPositive.lo = N3.frac (75564831903720078808221808660421971489641454669235726302560045378876316851498796056921024228541121980371385492287905873860969352392783407559156611369856730909) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9c037dbf7f5b7d4e
  have hBridge10 : q11EdgeS004G007082P07AtanPositive.hi = N3.frac (377824159518931294717332903585670678846437784492842988071477790431634574148516868209407073711543401459025663122656842916343278992352418090831194354883275185263) (((477313995361328125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d88a303d52f46e25
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1141950850232 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (75564831903720078808221808660421971489641454669235726302560045378876316851498796056921024228541121980371385492287905873860969352392783407559156611369856730909 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 68937311362630368449676615085637705331256789071911473657488699245743743583495414951545077302177579445621665573652147572367221179202669561783403381664602128384 rfl
  have hInt13 : (75564831903720078808221808660421971489641454669235726302560045378876316851498796056921024228541121980371385492287905873860969352392783407559156611369856730909 : Int) * 1099511627776 < ((1141950850232 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3819244939359881294310698083951548557542711132889064176688469692238249156655717173406646874270153467010662839135096838779592443821657503816596618335397871615 rfl
  have hBridge14 : (rdn q11EdgeS004G007082P07AtanPositive.lo) = N3.frac (1141950850232) 1099511627776 := root129_rdn_cert (1141950850232 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1141950850234 : Int)-1) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) < (377824159518931294717332903585670678846437784492842988071477790431634574148516868209407073711543401459025663122656842916343278992352418090831194354883275185263 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 344732916450276354876802178648283894149725396886784221891256982140257106088130965518951653156235541425854777582327481471625083476546894551932113426669096665087 rfl
  have hInt17 : (377824159518931294717332903585670678846437784492842988071477790431634574148516868209407073711543401459025663122656842916343278992352418090831194354883275185263 : Int) * 1099511627776 ≤ (1141950850234 : Int) * ((477313995361328125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19049865059674893843134387199662375294272104137218467279628862549652857612624695105806967726003123137306864481608740584108984638574740776067886573330903334912 rfl
  have hBridge18 : (rup q11EdgeS004G007082P07AtanPositive.hi) = N3.frac (1141950850234) 1099511627776 := root129_rup_cert (1141950850234 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G007082P07AtanValue.lo = N3.frac (142743856279) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G007082P07AtanValue.hi = N3.frac (570975425117) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1141950850232 : Int) * 137438953472 = (142743856279 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G007082P07AtanPositive.lo) = q11EdgeS004G007082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1141950850234 : Int) * 549755813888 = (570975425117 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G007082P07AtanPositive.hi) = q11EdgeS004G007082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G007082P07 : EV := ⟨⟨((-201938585111 : Rat) / 1099511627776), ((-100969292551 : Rat) / 549755813888)⟩, ⟨((238373200873 : Rat) / 1099511627776), ((14898325055 : Rat) / 68719476736)⟩, ⟨((142743856279 : Rat) / 137438953472), ((570975425117 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G007082P07AtU_exact : edge q11EdgeS004G007082P07U q11EdgeS004G007082Y = q11EdgeS004G007082P07 := by
  refine q11Edge082_exact q11EdgeS004G007082P07U q11EdgeS004G007082Y q11EdgeS004G007082P07LogArgument q11EdgeS004G007082P07AtanArgument q11EdgeS004G007082P07LogValue q11EdgeS004G007082P07AtanValue q11EdgeS004G007082P07
    q11EdgeS004G007082P07LogArgument_exact q11EdgeS004G007082P07AtanArgument_exact q11EdgeS004G007082P07LogValue_exact q11EdgeS004G007082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G007082P07U = N3.frac (29165809277072501027) (27249992725005880625) := rfl
  have hBridge5 : q11EdgeS004G007082Y = N3.frac (27479955574000000) (43599988360009409) := rfl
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
  have hInt17 : 0 < (27249992725005880625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27249992725005880624 rfl
  have hInt18 : (0 : Int) * 27249992725005880625 ≤ (29165809277072501027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29165809277072501027 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G007082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (43599988360009409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43599988360009408 rfl
  have hInt22 : (0 : Int) * 43599988360009409 ≤ (27479955574000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27479955574000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G007082P07LogValue.lo = N3.frac (238373200873) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G007082P07LogValue.hi = N3.frac (14898325055) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (238373200873 : Int) * (1099511627776 : Int) = (238373200873 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.lo) = N3.frac (238373200873) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (14898325055 : Int) * (68719476736 : Int) = (14898325055 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.hi) = N3.frac (14898325055) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G007082P07AtanValue.lo = N3.frac (142743856279) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G007082P07AtanValue.hi = N3.frac (570975425117) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((238373200873 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-861138426903 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.lo) - (1 : Rat)) = N3.frac (-861138426903) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (27249992725005880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (29961683857955373745166090240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29165809277072501027 : Int) * (-861138426903 : Int) * (29961683857955373745166090240000 : Int) = (-25115799120211137199470631929381 : Int) * 27249992725005880625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.lo) - (1 : Rat))) = N3.frac (-25115799120211137199470631929381) (29961683857955373745166090240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (46815131028055271476822016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27479955574000000 : Int) * (142743856279 : Int) * (46815131028055271476822016 : Int) = (30645272101627819915203125 : Int) * 43599988360009409 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G007082Y * q11EdgeS004G007082P07AtanValue.lo) = N3.frac (30645272101627819915203125) (46815131028055271476822016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (29961683857955373745166090240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (46815131028055271476822016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (29961683857955373745166090240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25115799120211137199470631929381 : Int) * 46815131028055271476822016 + (30645272101627819915203125 : Int) * 29961683857955373745166090240000) * (29961683857955373745166090240000 : Int) = (-5502824975169332453740631929381 : Int) * 29961683857955373745166090240000 * 46815131028055271476822016 := rfl
  have hBridge57 : ((q11EdgeS004G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P07AtanValue.lo)) = N3.frac (-5502824975169332453740631929381) (29961683857955373745166090240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((14898325055 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-53821151681 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.hi) - (1 : Rat)) = N3.frac (-53821151681) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (27249992725005880625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1872605241122210859072880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29165809277072501027 : Int) * (-53821151681 : Int) * (1872605241122210859072880640000 : Int) = (-1569737445000436033408195276387 : Int) * 27249992725005880625 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS004G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1569737445000436033408195276387) (1872605241122210859072880640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (43599988360009409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (187260524112221085907288064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27479955574000000 : Int) * (570975425117 : Int) * (187260524112221085907288064 : Int) = (122581088406725966813734375 : Int) * 43599988360009409 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G007082Y * q11EdgeS004G007082P07AtanValue.hi) = N3.frac (122581088406725966813734375) (187260524112221085907288064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1872605241122210859072880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (187260524112221085907288064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1872605241122210859072880640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1569737445000436033408195276387 : Int) * 187260524112221085907288064 + (122581088406725966813734375 : Int) * 1872605241122210859072880640000) * (1872605241122210859072880640000 : Int) = (-343926560933176365270851526387 : Int) * 1872605241122210859072880640000 * 187260524112221085907288064 := rfl
  have hBridge77 : ((q11EdgeS004G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P07AtanValue.hi)) = N3.frac (-343926560933176365270851526387) (1872605241122210859072880640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (29961683857955373745166090240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-201938585111 : Int) * 29961683857955373745166090240000 ≤ (-5502824975169332453740631929381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3736568030370905976763626553344 rfl
  have hInt80 : (-5502824975169332453740631929381 : Int) * 1099511627776 < ((-201938585111 : Int)+1) * 29961683857955373745166090240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26225115827584467768402463686655 rfl
  have hBridge81 : (rdn ((q11EdgeS004G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P07AtanValue.lo))) = N3.frac (-201938585111) 1099511627776 := root129_rdn_cert (-201938585111 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1872605241122210859072880640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-201938585102 : Int)-1) * 1872605241122210859072880640000 < (-343926560933176365270851526387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1643017847354529896616519794687 rfl
  have hInt84 : (-343926560933176365270851526387 : Int) * 1099511627776 ≤ (-201938585102 : Int) * 1872605241122210859072880640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229587393767680962456360845312 rfl
  have hBridge85 : (rup ((q11EdgeS004G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P07AtanValue.hi))) = N3.frac (-201938585102) 1099511627776 := root129_rup_cert (-201938585102 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G007082P07.g.lo = N3.frac (-201938585111) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-201938585111 : Int) * 1099511627776 = (-201938585111 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P07AtanValue.lo))) = q11EdgeS004G007082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G007082P07.g.hi = N3.frac (-100969292551) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-201938585102 : Int) * 549755813888 = (-100969292551 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS004G007082Y * q11EdgeS004G007082P07AtanValue.hi))) = q11EdgeS004G007082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G007082P07.l.lo = N3.frac (238373200873) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (238373200873 : Int) * 1099511627776 = (238373200873 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.lo) = q11EdgeS004G007082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G007082P07.l.hi = N3.frac (14898325055) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (14898325055 : Int) * 68719476736 = (14898325055 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G007082P07LogValue.hi) = q11EdgeS004G007082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G007082P07.a.lo = N3.frac (142743856279) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (142743856279 : Int) * 137438953472 = (142743856279 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G007082P07AtanValue.lo = q11EdgeS004G007082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G007082P07.a.hi = N3.frac (570975425117) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (570975425117 : Int) * 549755813888 = (570975425117 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G007082P07AtanValue.hi = q11EdgeS004G007082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G007082P07_exact : edge (q11EdgeS004G007082X - pinnedEdge 7) q11EdgeS004G007082Y = q11EdgeS004G007082P07 := by
  rw [q11EdgeS004G007082P07U_exact]
  exact q11EdgeS004G007082P07AtU_exact

end Li2Lean.P0.Q11Data
end
