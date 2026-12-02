/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G038.Coordinates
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
def q11EdgeS003G038082P07U : Rat := ((754688945678444913707 : Rat) / 661218674969851855625)
def q11EdgeS003G038082P07LogArgument : Rat := ((688264375610117850344505301664898676481849 : Rat) / 437210136128886592846216504359255844140625)
def q11EdgeS003G038082P07AtanArgument : Rat := ((754688945678444913707 : Rat) / 344541682356250000000)
theorem q11EdgeS003G038082P07U_exact : q11EdgeS003G038082X - pinnedEdge 7 = q11EdgeS003G038082P07U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (661218674969851855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 32 - (36 : Int) * 5289749399758814845000) * (661218674969851855625 : Int) = (754688945678444913707 : Int) * 5289749399758814845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G038082X - pinnedEdge 7) = N3.frac (754688945678444913707) (661218674969851855625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082P07U = N3.frac (754688945678444913707) (661218674969851855625) := rfl
  have hInt9 : (661218674969851855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (661218674969851855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (754688945678444913707 : Int) * 661218674969851855625 = (754688945678444913707 : Int) * 661218674969851855625 := rfl
  have hBridge12 : (q11EdgeS003G038082X - pinnedEdge 7) = q11EdgeS003G038082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082P07LogArgument_exact : q11EdgeS003G038082P07U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082P07LogArgument := by
  have hBridge1 : q11EdgeS003G038082P07U = N3.frac (754688945678444913707) (661218674969851855625) := rfl
  have hInt2 : (661218674969851855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (661218674969851855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (437210136128886592846216504359255844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (754688945678444913707 : Int) * (754688945678444913707 : Int) * (437210136128886592846216504359255844140625 : Int) = (569555404729242777792591239164898676481849 : Int) * 661218674969851855625 * 661218674969851855625 := rfl
  have hBridge6 : (q11EdgeS003G038082P07U * q11EdgeS003G038082P07U) = N3.frac (569555404729242777792591239164898676481849) (437210136128886592846216504359255844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07U ^ 2) = (q11EdgeS003G038082P07U * q11EdgeS003G038082P07U) := pow_two q11EdgeS003G038082P07U
  have hBridge8 : (q11EdgeS003G038082P07U ^ 2) = N3.frac (569555404729242777792591239164898676481849) (437210136128886592846216504359255844140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt10 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1119257948489949677686314251159694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (551266691770000000 : Int) * (551266691770000000 : Int) * (1119257948489949677686314251159694961 : Int) = (303894965455040185732900000000000000 : Int) * 1057949879951762969 * 1057949879951762969 := rfl
  have hBridge14 : (q11EdgeS003G038082Y * q11EdgeS003G038082Y) = N3.frac (303894965455040185732900000000000000) (1119257948489949677686314251159694961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G038082Y ^ 2) = (q11EdgeS003G038082Y * q11EdgeS003G038082Y) := pow_two q11EdgeS003G038082Y
  have hBridge16 : (q11EdgeS003G038082Y ^ 2) = N3.frac (303894965455040185732900000000000000) (1119257948489949677686314251159694961) := hBridge15.trans hBridge14
  have hInt17 : (437210136128886592846216504359255844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1119257948489949677686314251159694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (437210136128886592846216504359255844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((569555404729242777792591239164898676481849 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 437210136128886592846216504359255844140625) * (437210136128886592846216504359255844140625 : Int) = (688264375610117850344505301664898676481849 : Int) * 437210136128886592846216504359255844140625 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082P07U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (688264375610117850344505301664898676481849) (437210136128886592846216504359255844140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082P07LogArgument = N3.frac (688264375610117850344505301664898676481849) (437210136128886592846216504359255844140625) := rfl
  have hInt23 : (437210136128886592846216504359255844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (437210136128886592846216504359255844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (688264375610117850344505301664898676481849 : Int) * 437210136128886592846216504359255844140625 = (688264375610117850344505301664898676481849 : Int) * 437210136128886592846216504359255844140625 := rfl
  have hBridge26 : ((q11EdgeS003G038082P07U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082P07AtanArgument_exact : q11EdgeS003G038082P07U / q11EdgeS003G038082Y = q11EdgeS003G038082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G038082P07U = N3.frac (754688945678444913707) (661218674969851855625) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (661218674969851855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (344541682356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (754688945678444913707 : Int) * 1057949879951762969 * (344541682356250000000 : Int) = (754688945678444913707 : Int) * 661218674969851855625 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082P07U / q11EdgeS003G038082Y) = N3.frac (754688945678444913707) (344541682356250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082P07AtanArgument = N3.frac (754688945678444913707) (344541682356250000000) := rfl
  have hInt10 : (344541682356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (344541682356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (754688945678444913707 : Int) * 344541682356250000000 = (754688945678444913707 : Int) * 344541682356250000000 := rfl
  have hBridge13 : (q11EdgeS003G038082P07U / q11EdgeS003G038082Y) = q11EdgeS003G038082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082P07LogK : Int := 1
def q11EdgeS003G038082P07LogDown : Rat := ((13522435735 : Rat) / 17179869184)
def q11EdgeS003G038082P07LogUp : Rat := ((865435887041 : Rat) / 1099511627776)
def q11EdgeS003G038082P07LogY : Rat := ((-3657433449 : Rat) / 30702304919)
theorem q11EdgeS003G038082P07LogK_exact : logRed q11EdgeS003G038082P07LogArgument = q11EdgeS003G038082P07LogK := by
  have hBridge1 : q11EdgeS003G038082P07LogArgument = N3.frac (688264375610117850344505301664898676481849) (437210136128886592846216504359255844140625) := rfl
  have hInt2 : (437210136128886592846216504359255844140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-52607095922233591847434043827732345732476 : Int) * 688264375610117850344505301664898676481849 + (82815074572982743418836367616805079067277 : Int) * 437210136128886592846216504359255844140625 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082P07LogArgument.num = (688264375610117850344505301664898676481849 : Int) ∧ q11EdgeS003G038082P07LogArgument.den = (437210136128886592846216504359255844140625 : Nat) := N3.canonical hInt2 (-52607095922233591847434043827732345732476) (82815074572982743418836367616805079067277) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 688264375610117850344505301664898676481849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (688264375610117850344505301664898676481849 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 688264375610117850344505301664898676481849 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 437210136128886592846216504359255844140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (437210136128886592846216504359255844140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 437210136128886592846216504359255844140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (437210136128886592846216504359255844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (437210136128886592846216504359255844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (688264375610117850344505301664898676481849 : Int) * 1 * (437210136128886592846216504359255844140625 : Int) = (688264375610117850344505301664898676481849 : Int) * 437210136128886592846216504359255844140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082P07LogArgument / pow2z (0 : Int)) = N3.frac (688264375610117850344505301664898676481849) (437210136128886592846216504359255844140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (437210136128886592846216504359255844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437210136128886592846216504359255844140624 rfl
  have hInt41 : (4 : Int) * 437210136128886592846216504359255844140625 < (688264375610117850344505301664898676481849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 315952582314807179648649887557672652883046 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G038082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G038082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 688264375610117850344505301664898676481849 : Int) - (Nat.log2 437210136128886592846216504359255844140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G038082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G038082P07LogDown_exact : rdn (q11EdgeS003G038082P07LogArgument / pow2z q11EdgeS003G038082P07LogK) = q11EdgeS003G038082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G038082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P07LogArgument = N3.frac (688264375610117850344505301664898676481849) (437210136128886592846216504359255844140625) := rfl
  have hInt10 : (437210136128886592846216504359255844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (874420272257773185692433008718511688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (688264375610117850344505301664898676481849 : Int) * 1 * (874420272257773185692433008718511688281250 : Int) = (688264375610117850344505301664898676481849 : Int) * 437210136128886592846216504359255844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P07LogArgument / pow2z q11EdgeS003G038082P07LogK) = N3.frac (688264375610117850344505301664898676481849) (874420272257773185692433008718511688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (874420272257773185692433008718511688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (865435887040 : Int) * 874420272257773185692433008718511688281250 ≤ (688264375610117850344505301664898676481849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148710272623589094953450044374236158237824 rfl
  have hInt18 : (688264375610117850344505301664898676481849 : Int) * 1099511627776 < ((865435887040 : Int)+1) * 874420272257773185692433008718511688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725709999634184090738982964344275530043425 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082P07LogArgument / pow2z q11EdgeS003G038082P07LogK)) = N3.frac (865435887040) 1099511627776 := root129_rdn_cert (865435887040 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P07LogDown = N3.frac (13522435735) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865435887040 : Int) * 17179869184 = (13522435735 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082P07LogArgument / pow2z q11EdgeS003G038082P07LogK)) = q11EdgeS003G038082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P07LogUp_exact : rup (q11EdgeS003G038082P07LogArgument / pow2z q11EdgeS003G038082P07LogK) = q11EdgeS003G038082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G038082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P07LogArgument = N3.frac (688264375610117850344505301664898676481849) (437210136128886592846216504359255844140625) := rfl
  have hInt10 : (437210136128886592846216504359255844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (874420272257773185692433008718511688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (688264375610117850344505301664898676481849 : Int) * 1 * (874420272257773185692433008718511688281250 : Int) = (688264375610117850344505301664898676481849 : Int) * 437210136128886592846216504359255844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P07LogArgument / pow2z q11EdgeS003G038082P07LogK) = N3.frac (688264375610117850344505301664898676481849) (874420272257773185692433008718511688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (874420272257773185692433008718511688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((865435887041 : Int)-1) * 874420272257773185692433008718511688281250 < (688264375610117850344505301664898676481849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148710272623589094953450044374236158237823 rfl
  have hInt18 : (688264375610117850344505301664898676481849 : Int) * 1099511627776 ≤ (865435887041 : Int) * 874420272257773185692433008718511688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 725709999634184090738982964344275530043426 rfl
  have hBridge19 : (rup (q11EdgeS003G038082P07LogArgument / pow2z q11EdgeS003G038082P07LogK)) = N3.frac (865435887041) 1099511627776 := root129_rup_cert (865435887041 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P07LogUp = N3.frac (865435887041) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865435887041 : Int) * 1099511627776 = (865435887041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082P07LogArgument / pow2z q11EdgeS003G038082P07LogK)) = q11EdgeS003G038082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P07LogY_exact : logCoordinate q11EdgeS003G038082P07LogDown = q11EdgeS003G038082P07LogY := by
  have hBridge1 : q11EdgeS003G038082P07LogDown = N3.frac (13522435735) (17179869184) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((13522435735 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (-3657433449 : Int) * 17179869184 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082P07LogDown - (1 : Rat)) = N3.frac (-3657433449) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((13522435735 : Int) * 1 + (1 : Int) * 17179869184) * (17179869184 : Int) = (30702304919 : Int) * 17179869184 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082P07LogDown + (1 : Rat)) = N3.frac (30702304919) (17179869184) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3657433449 : Int) * 17179869184 * (30702304919 : Int) = (-3657433449 : Int) * 17179869184 * (30702304919 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082P07LogDown - (1 : Rat)) / (q11EdgeS003G038082P07LogDown + (1 : Rat))) = N3.frac (-3657433449) (30702304919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082P07LogDown = ((q11EdgeS003G038082P07LogDown - (1 : Rat)) / (q11EdgeS003G038082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082P07LogDown = N3.frac (-3657433449) (30702304919) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt23 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3657433449 : Int) * 30702304919 = (-3657433449 : Int) * 30702304919 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082P07LogDown = q11EdgeS003G038082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082P07LogH0 : Rat := ((287897323155801074406850694445437525279850073575382147790817543741825881823723767177706949289910427182573772 : Rat) / 286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385)
def q11EdgeS003G038082P07LogH1 : Rat := ((306583180662200960793656663034283549565151375915478790341230342398061242512099608334561 : Rat) / 911905486595145308116516709490077291705223712544650093166386692191071492691028253676355)
def q11EdgeS003G038082P07LogH2 : Rat := ((65154629205471220839412142690098364027714731443466491584032503392 : Rat) / 322467991697372245520441566123096880285835559391634229555401995185)
def q11EdgeS003G038082P07LogH3 : Rat := ((9883229257372520080540078261750397597973271 : Rat) / 68418673117712627719398497035865438041057517)
def q11EdgeS003G038082P07LogH4 : Rat := ((10489338175636543882580 : Rat) / 93320521206585908059539)
def q11EdgeS003G038082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P07LogP1 : Rat := ((13376819433864035601 : Rat) / 942631527339251596561)
def q11EdgeS003G038082P07LogP2 : Rat := ((178939298166202537926267825985795431201 : Rat) / 888554196333930230122058403063187507026721)
def q11EdgeS003G038082P07LogP3 : Rat := ((2393638681191649297179571983554298820764751501893810186801 : Rat) / 837579199213953884468679392527524364378793660757491505338706481)
def q11EdgeS003G038082P07LogP4 : Rat := ((32019272428213134952312764696901279960028012509682119752767447826765524302401 : Rat) / 789528559822636630403910570987079906238288928610086660750118348217377915749808011841)
def q11EdgeS003G038082P07LogP5 : Rat := ((428316025675908352392042784506081062636734861231814939927091460278427076219026959035338153778001 : Rat) / 744234512223571640534109324154080964793647102537541679364997074318911496161764482361740826653288442878801)
def q11EdgeS003G038082P07LogP6 : Rat := ((5729506136096898102867704858828354940280790350504350256778527470961494269903690356110386115369206926631238514613601 : Rat) / 701538914955888247398206317041257894122457456233992499491844271680424434726603389771548145970515883867720509206609890271403361)
theorem q11EdgeS003G038082P07LogH6_exact : hsum (q11EdgeS003G038082P07LogY ^ 2) 6 0 = q11EdgeS003G038082P07LogH6 := by
  have hBridge1 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt2 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge6 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge8 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082P07LogH5_exact : hsum (q11EdgeS003G038082P07LogY ^ 2) 5 1 = q11EdgeS003G038082P07LogH5 := by
  have hBridge1 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt2 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge6 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge8 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13376819433864035601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 942631527339251596561 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH6)) = q11EdgeS003G038082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P07LogY ^ 2) 5 0 q11EdgeS003G038082P07LogH6 q11EdgeS003G038082P07LogH5 q11EdgeS003G038082P07LogH6_exact hBridge32
theorem q11EdgeS003G038082P07LogH4_exact : hsum (q11EdgeS003G038082P07LogY ^ 2) 4 2 = q11EdgeS003G038082P07LogH4 := by
  have hBridge1 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt2 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge6 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge8 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P07LogH4 = N3.frac (10489338175636543882580) (93320521206585908059539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10368946800731767562171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13376819433864035601 : Int) * (1 : Int) * (10368946800731767562171 : Int) = (13376819433864035601 : Int) * 942631527339251596561 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH5) = N3.frac (13376819433864035601) (10368946800731767562171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10368946800731767562171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (93320521206585908059539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10368946800731767562171 + (13376819433864035601 : Int) * 9) * (93320521206585908059539 : Int) = (10489338175636543882580 : Int) * 9 * 10368946800731767562171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH5)) = N3.frac (10489338175636543882580) (93320521206585908059539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (93320521206585908059539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93320521206585908059539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10489338175636543882580 : Int) * 93320521206585908059539 = (10489338175636543882580 : Int) * 93320521206585908059539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH5)) = q11EdgeS003G038082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P07LogY ^ 2) 4 1 q11EdgeS003G038082P07LogH5 q11EdgeS003G038082P07LogH4 q11EdgeS003G038082P07LogH5_exact hBridge32
theorem q11EdgeS003G038082P07LogH3_exact : hsum (q11EdgeS003G038082P07LogY ^ 2) 3 3 = q11EdgeS003G038082P07LogH3 := by
  have hBridge1 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt2 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge6 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge8 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P07LogH3 = N3.frac (9883229257372520080540078261750397597973271) (68418673117712627719398497035865438041057517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P07LogH4 = N3.frac (10489338175636543882580) (93320521206585908059539) := rfl
  have hInt19 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93320521206585908059539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9774096159673232531342642433695062577293931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13376819433864035601 : Int) * (10489338175636543882580 : Int) * (9774096159673232531342642433695062577293931 : Int) = (15590442528469649885347975436476431525620 : Int) * 942631527339251596561 * 93320521206585908059539 := rfl
  have hBridge23 : ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH4) = N3.frac (15590442528469649885347975436476431525620) (9774096159673232531342642433695062577293931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9774096159673232531342642433695062577293931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68418673117712627719398497035865438041057517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9774096159673232531342642433695062577293931 + (15590442528469649885347975436476431525620 : Int) * 7) * (68418673117712627719398497035865438041057517 : Int) = (9883229257372520080540078261750397597973271 : Int) * 7 * 9774096159673232531342642433695062577293931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH4)) = N3.frac (9883229257372520080540078261750397597973271) (68418673117712627719398497035865438041057517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68418673117712627719398497035865438041057517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68418673117712627719398497035865438041057517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9883229257372520080540078261750397597973271 : Int) * 68418673117712627719398497035865438041057517 = (9883229257372520080540078261750397597973271 : Int) * 68418673117712627719398497035865438041057517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH4)) = q11EdgeS003G038082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P07LogY ^ 2) 3 2 q11EdgeS003G038082P07LogH4 q11EdgeS003G038082P07LogH3 q11EdgeS003G038082P07LogH4_exact hBridge32
theorem q11EdgeS003G038082P07LogH2_exact : hsum (q11EdgeS003G038082P07LogY ^ 2) 2 4 = q11EdgeS003G038082P07LogH2 := by
  have hBridge1 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt2 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge6 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge8 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P07LogH2 = N3.frac (65154629205471220839412142690098364027714731443466491584032503392) (322467991697372245520441566123096880285835559391634229555401995185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P07LogH3 = N3.frac (9883229257372520080540078261750397597973271) (68418673117712627719398497035865438041057517) := rfl
  have hInt19 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68418673117712627719398497035865438041057517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (64493598339474449104088313224619376057167111878326845911080399037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13376819433864035601 : Int) * (9883229257372520080540078261750397597973271 : Int) * (64493598339474449104088313224619376057167111878326845911080399037 : Int) = (132206173199354347064765893095797594109523913027929134590420871 : Int) * 942631527339251596561 * 68418673117712627719398497035865438041057517 := rfl
  have hBridge23 : ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH3) = N3.frac (132206173199354347064765893095797594109523913027929134590420871) (64493598339474449104088313224619376057167111878326845911080399037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (64493598339474449104088313224619376057167111878326845911080399037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (322467991697372245520441566123096880285835559391634229555401995185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 64493598339474449104088313224619376057167111878326845911080399037 + (132206173199354347064765893095797594109523913027929134590420871 : Int) * 5) * (322467991697372245520441566123096880285835559391634229555401995185 : Int) = (65154629205471220839412142690098364027714731443466491584032503392 : Int) * 5 * 64493598339474449104088313224619376057167111878326845911080399037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH3)) = N3.frac (65154629205471220839412142690098364027714731443466491584032503392) (322467991697372245520441566123096880285835559391634229555401995185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (322467991697372245520441566123096880285835559391634229555401995185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (322467991697372245520441566123096880285835559391634229555401995185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65154629205471220839412142690098364027714731443466491584032503392 : Int) * 322467991697372245520441566123096880285835559391634229555401995185 = (65154629205471220839412142690098364027714731443466491584032503392 : Int) * 322467991697372245520441566123096880285835559391634229555401995185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH3)) = q11EdgeS003G038082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P07LogY ^ 2) 2 3 q11EdgeS003G038082P07LogH3 q11EdgeS003G038082P07LogH2 q11EdgeS003G038082P07LogH3_exact hBridge32
theorem q11EdgeS003G038082P07LogH1_exact : hsum (q11EdgeS003G038082P07LogY ^ 2) 1 5 = q11EdgeS003G038082P07LogH1 := by
  have hBridge1 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt2 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge6 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge8 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P07LogH1 = N3.frac (306583180662200960793656663034283549565151375915478790341230342398061242512099608334561) (911905486595145308116516709490077291705223712544650093166386692191071492691028253676355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P07LogH2 = N3.frac (65154629205471220839412142690098364027714731443466491584032503392) (322467991697372245520441566123096880285835559391634229555401995185) := rfl
  have hInt19 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (322467991697372245520441566123096880285835559391634229555401995185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303968495531715102705505569830025763901741237514883364388795564063690497563676084558785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13376819433864035601 : Int) * (65154629205471220839412142690098364027714731443466491584032503392 : Int) * (303968495531715102705505569830025763901741237514883364388795564063690497563676084558785 : Int) = (871561710161952696050364401419261887803379466865141984144926111456914982807841258592 : Int) * 942631527339251596561 * 322467991697372245520441566123096880285835559391634229555401995185 := rfl
  have hBridge23 : ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH2) = N3.frac (871561710161952696050364401419261887803379466865141984144926111456914982807841258592) (303968495531715102705505569830025763901741237514883364388795564063690497563676084558785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303968495531715102705505569830025763901741237514883364388795564063690497563676084558785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (911905486595145308116516709490077291705223712544650093166386692191071492691028253676355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 303968495531715102705505569830025763901741237514883364388795564063690497563676084558785 + (871561710161952696050364401419261887803379466865141984144926111456914982807841258592 : Int) * 3) * (911905486595145308116516709490077291705223712544650093166386692191071492691028253676355 : Int) = (306583180662200960793656663034283549565151375915478790341230342398061242512099608334561 : Int) * 3 * 303968495531715102705505569830025763901741237514883364388795564063690497563676084558785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH2)) = N3.frac (306583180662200960793656663034283549565151375915478790341230342398061242512099608334561) (911905486595145308116516709490077291705223712544650093166386692191071492691028253676355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (911905486595145308116516709490077291705223712544650093166386692191071492691028253676355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (911905486595145308116516709490077291705223712544650093166386692191071492691028253676355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306583180662200960793656663034283549565151375915478790341230342398061242512099608334561 : Int) * 911905486595145308116516709490077291705223712544650093166386692191071492691028253676355 = (306583180662200960793656663034283549565151375915478790341230342398061242512099608334561 : Int) * 911905486595145308116516709490077291705223712544650093166386692191071492691028253676355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH2)) = q11EdgeS003G038082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P07LogY ^ 2) 1 4 q11EdgeS003G038082P07LogH2 q11EdgeS003G038082P07LogH1 q11EdgeS003G038082P07LogH2_exact hBridge32
theorem q11EdgeS003G038082P07LogH0_exact : hsum (q11EdgeS003G038082P07LogY ^ 2) 0 6 = q11EdgeS003G038082P07LogH0 := by
  have hBridge1 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt2 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge6 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge8 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P07LogH0 = N3.frac (287897323155801074406850694445437525279850073575382147790817543741825881823723767177706949289910427182573772) (286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P07LogH1 = N3.frac (306583180662200960793656663034283549565151375915478790341230342398061242512099608334561) (911905486595145308116516709490077291705223712544650093166386692191071492691028253676355) := rfl
  have hInt19 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (911905486595145308116516709490077291705223712544650093166386692191071492691028253676355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13376819433864035601 : Int) * (306583180662200960793656663034283549565151375915478790341230342398061242512099608334561 : Int) * (286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385 : Int) = (1367035949725992801218604646116353834295939098428601235293670129044955801444441468436731028394376674235387 : Int) * 942631527339251596561 * 911905486595145308116516709490077291705223712544650093166386692191071492691028253676355 := rfl
  have hBridge23 : ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH1) = N3.frac (1367035949725992801218604646116353834295939098428601235293670129044955801444441468436731028394376674235387) (286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385 + (1367035949725992801218604646116353834295939098428601235293670129044955801444441468436731028394376674235387 : Int) * 1) * (286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385 : Int) = (287897323155801074406850694445437525279850073575382147790817543741825881823723767177706949289910427182573772 : Int) * 1 * 286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH1)) = N3.frac (287897323155801074406850694445437525279850073575382147790817543741825881823723767177706949289910427182573772) (286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287897323155801074406850694445437525279850073575382147790817543741825881823723767177706949289910427182573772 : Int) * 286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385 = (287897323155801074406850694445437525279850073575382147790817543741825881823723767177706949289910427182573772 : Int) * 286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P07LogY ^ 2) * q11EdgeS003G038082P07LogH1)) = q11EdgeS003G038082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P07LogY ^ 2) 0 5 q11EdgeS003G038082P07LogH1 q11EdgeS003G038082P07LogH0 q11EdgeS003G038082P07LogH1_exact hBridge32
theorem q11EdgeS003G038082P07LogP0_exact : (q11EdgeS003G038082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P07LogP0 := by
  have hBridge1 : q11EdgeS003G038082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082P07LogP1_exact : (q11EdgeS003G038082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P07LogP1 := by
  have hBridge1 : q11EdgeS003G038082P07LogP1 = N3.frac (13376819433864035601) (942631527339251596561) := rfl
  have hBridge2 : q11EdgeS003G038082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt4 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge8 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge10 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13376819433864035601 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 1 * 942631527339251596561 := rfl
  have hBridge15 : (q11EdgeS003G038082P07LogP0 * (q11EdgeS003G038082P07LogY ^ 2)) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13376819433864035601 : Int) * 942631527339251596561 = (13376819433864035601 : Int) * 942631527339251596561 := rfl
  have hBridge19 : (q11EdgeS003G038082P07LogP0 * (q11EdgeS003G038082P07LogY ^ 2)) = q11EdgeS003G038082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P07LogY ^ 2) 0 q11EdgeS003G038082P07LogP0 q11EdgeS003G038082P07LogP1 q11EdgeS003G038082P07LogP0_exact hBridge19
theorem q11EdgeS003G038082P07LogP2_exact : (q11EdgeS003G038082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P07LogP2 := by
  have hBridge1 : q11EdgeS003G038082P07LogP2 = N3.frac (178939298166202537926267825985795431201) (888554196333930230122058403063187507026721) := rfl
  have hBridge2 : q11EdgeS003G038082P07LogP1 = N3.frac (13376819433864035601) (942631527339251596561) := rfl
  have hBridge3 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt4 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge8 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge10 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge9.trans hBridge8
  have hInt11 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (888554196333930230122058403063187507026721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13376819433864035601 : Int) * (13376819433864035601 : Int) * (888554196333930230122058403063187507026721 : Int) = (178939298166202537926267825985795431201 : Int) * 942631527339251596561 * 942631527339251596561 := rfl
  have hBridge15 : (q11EdgeS003G038082P07LogP1 * (q11EdgeS003G038082P07LogY ^ 2)) = N3.frac (178939298166202537926267825985795431201) (888554196333930230122058403063187507026721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (888554196333930230122058403063187507026721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (888554196333930230122058403063187507026721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178939298166202537926267825985795431201 : Int) * 888554196333930230122058403063187507026721 = (178939298166202537926267825985795431201 : Int) * 888554196333930230122058403063187507026721 := rfl
  have hBridge19 : (q11EdgeS003G038082P07LogP1 * (q11EdgeS003G038082P07LogY ^ 2)) = q11EdgeS003G038082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P07LogY ^ 2) 1 q11EdgeS003G038082P07LogP1 q11EdgeS003G038082P07LogP2 q11EdgeS003G038082P07LogP1_exact hBridge19
theorem q11EdgeS003G038082P07LogP3_exact : (q11EdgeS003G038082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P07LogP3 := by
  have hBridge1 : q11EdgeS003G038082P07LogP3 = N3.frac (2393638681191649297179571983554298820764751501893810186801) (837579199213953884468679392527524364378793660757491505338706481) := rfl
  have hBridge2 : q11EdgeS003G038082P07LogP2 = N3.frac (178939298166202537926267825985795431201) (888554196333930230122058403063187507026721) := rfl
  have hBridge3 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt4 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge8 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge10 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge9.trans hBridge8
  have hInt11 : (888554196333930230122058403063187507026721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (837579199213953884468679392527524364378793660757491505338706481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (178939298166202537926267825985795431201 : Int) * (13376819433864035601 : Int) * (837579199213953884468679392527524364378793660757491505338706481 : Int) = (2393638681191649297179571983554298820764751501893810186801 : Int) * 888554196333930230122058403063187507026721 * 942631527339251596561 := rfl
  have hBridge15 : (q11EdgeS003G038082P07LogP2 * (q11EdgeS003G038082P07LogY ^ 2)) = N3.frac (2393638681191649297179571983554298820764751501893810186801) (837579199213953884468679392527524364378793660757491505338706481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (837579199213953884468679392527524364378793660757491505338706481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (837579199213953884468679392527524364378793660757491505338706481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2393638681191649297179571983554298820764751501893810186801 : Int) * 837579199213953884468679392527524364378793660757491505338706481 = (2393638681191649297179571983554298820764751501893810186801 : Int) * 837579199213953884468679392527524364378793660757491505338706481 := rfl
  have hBridge19 : (q11EdgeS003G038082P07LogP2 * (q11EdgeS003G038082P07LogY ^ 2)) = q11EdgeS003G038082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P07LogY ^ 2) 2 q11EdgeS003G038082P07LogP2 q11EdgeS003G038082P07LogP3 q11EdgeS003G038082P07LogP2_exact hBridge19
theorem q11EdgeS003G038082P07LogP4_exact : (q11EdgeS003G038082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P07LogP4 := by
  have hBridge1 : q11EdgeS003G038082P07LogP4 = N3.frac (32019272428213134952312764696901279960028012509682119752767447826765524302401) (789528559822636630403910570987079906238288928610086660750118348217377915749808011841) := rfl
  have hBridge2 : q11EdgeS003G038082P07LogP3 = N3.frac (2393638681191649297179571983554298820764751501893810186801) (837579199213953884468679392527524364378793660757491505338706481) := rfl
  have hBridge3 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt4 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge8 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge10 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge9.trans hBridge8
  have hInt11 : (837579199213953884468679392527524364378793660757491505338706481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (789528559822636630403910570987079906238288928610086660750118348217377915749808011841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2393638681191649297179571983554298820764751501893810186801 : Int) * (13376819433864035601 : Int) * (789528559822636630403910570987079906238288928610086660750118348217377915749808011841 : Int) = (32019272428213134952312764696901279960028012509682119752767447826765524302401 : Int) * 837579199213953884468679392527524364378793660757491505338706481 * 942631527339251596561 := rfl
  have hBridge15 : (q11EdgeS003G038082P07LogP3 * (q11EdgeS003G038082P07LogY ^ 2)) = N3.frac (32019272428213134952312764696901279960028012509682119752767447826765524302401) (789528559822636630403910570987079906238288928610086660750118348217377915749808011841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (789528559822636630403910570987079906238288928610086660750118348217377915749808011841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (789528559822636630403910570987079906238288928610086660750118348217377915749808011841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32019272428213134952312764696901279960028012509682119752767447826765524302401 : Int) * 789528559822636630403910570987079906238288928610086660750118348217377915749808011841 = (32019272428213134952312764696901279960028012509682119752767447826765524302401 : Int) * 789528559822636630403910570987079906238288928610086660750118348217377915749808011841 := rfl
  have hBridge19 : (q11EdgeS003G038082P07LogP3 * (q11EdgeS003G038082P07LogY ^ 2)) = q11EdgeS003G038082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P07LogY ^ 2) 3 q11EdgeS003G038082P07LogP3 q11EdgeS003G038082P07LogP4 q11EdgeS003G038082P07LogP3_exact hBridge19
theorem q11EdgeS003G038082P07LogP5_exact : (q11EdgeS003G038082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P07LogP5 := by
  have hBridge1 : q11EdgeS003G038082P07LogP5 = N3.frac (428316025675908352392042784506081062636734861231814939927091460278427076219026959035338153778001) (744234512223571640534109324154080964793647102537541679364997074318911496161764482361740826653288442878801) := rfl
  have hBridge2 : q11EdgeS003G038082P07LogP4 = N3.frac (32019272428213134952312764696901279960028012509682119752767447826765524302401) (789528559822636630403910570987079906238288928610086660750118348217377915749808011841) := rfl
  have hBridge3 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt4 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge8 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge10 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge9.trans hBridge8
  have hInt11 : (789528559822636630403910570987079906238288928610086660750118348217377915749808011841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (744234512223571640534109324154080964793647102537541679364997074318911496161764482361740826653288442878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32019272428213134952312764696901279960028012509682119752767447826765524302401 : Int) * (13376819433864035601 : Int) * (744234512223571640534109324154080964793647102537541679364997074318911496161764482361740826653288442878801 : Int) = (428316025675908352392042784506081062636734861231814939927091460278427076219026959035338153778001 : Int) * 789528559822636630403910570987079906238288928610086660750118348217377915749808011841 * 942631527339251596561 := rfl
  have hBridge15 : (q11EdgeS003G038082P07LogP4 * (q11EdgeS003G038082P07LogY ^ 2)) = N3.frac (428316025675908352392042784506081062636734861231814939927091460278427076219026959035338153778001) (744234512223571640534109324154080964793647102537541679364997074318911496161764482361740826653288442878801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (744234512223571640534109324154080964793647102537541679364997074318911496161764482361740826653288442878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (744234512223571640534109324154080964793647102537541679364997074318911496161764482361740826653288442878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (428316025675908352392042784506081062636734861231814939927091460278427076219026959035338153778001 : Int) * 744234512223571640534109324154080964793647102537541679364997074318911496161764482361740826653288442878801 = (428316025675908352392042784506081062636734861231814939927091460278427076219026959035338153778001 : Int) * 744234512223571640534109324154080964793647102537541679364997074318911496161764482361740826653288442878801 := rfl
  have hBridge19 : (q11EdgeS003G038082P07LogP4 * (q11EdgeS003G038082P07LogY ^ 2)) = q11EdgeS003G038082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P07LogY ^ 2) 4 q11EdgeS003G038082P07LogP4 q11EdgeS003G038082P07LogP5 q11EdgeS003G038082P07LogP4_exact hBridge19
theorem q11EdgeS003G038082P07LogP6_exact : (q11EdgeS003G038082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P07LogP6 := by
  have hBridge1 : q11EdgeS003G038082P07LogP6 = N3.frac (5729506136096898102867704858828354940280790350504350256778527470961494269903690356110386115369206926631238514613601) (701538914955888247398206317041257894122457456233992499491844271680424434726603389771548145970515883867720509206609890271403361) := rfl
  have hBridge2 : q11EdgeS003G038082P07LogP5 = N3.frac (428316025675908352392042784506081062636734861231814939927091460278427076219026959035338153778001) (744234512223571640534109324154080964793647102537541679364997074318911496161764482361740826653288442878801) := rfl
  have hBridge3 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hInt4 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge8 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge10 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge9.trans hBridge8
  have hInt11 : (744234512223571640534109324154080964793647102537541679364997074318911496161764482361740826653288442878801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (701538914955888247398206317041257894122457456233992499491844271680424434726603389771548145970515883867720509206609890271403361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (428316025675908352392042784506081062636734861231814939927091460278427076219026959035338153778001 : Int) * (13376819433864035601 : Int) * (701538914955888247398206317041257894122457456233992499491844271680424434726603389771548145970515883867720509206609890271403361 : Int) = (5729506136096898102867704858828354940280790350504350256778527470961494269903690356110386115369206926631238514613601 : Int) * 744234512223571640534109324154080964793647102537541679364997074318911496161764482361740826653288442878801 * 942631527339251596561 := rfl
  have hBridge15 : (q11EdgeS003G038082P07LogP5 * (q11EdgeS003G038082P07LogY ^ 2)) = N3.frac (5729506136096898102867704858828354940280790350504350256778527470961494269903690356110386115369206926631238514613601) (701538914955888247398206317041257894122457456233992499491844271680424434726603389771548145970515883867720509206609890271403361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (701538914955888247398206317041257894122457456233992499491844271680424434726603389771548145970515883867720509206609890271403361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (701538914955888247398206317041257894122457456233992499491844271680424434726603389771548145970515883867720509206609890271403361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5729506136096898102867704858828354940280790350504350256778527470961494269903690356110386115369206926631238514613601 : Int) * 701538914955888247398206317041257894122457456233992499491844271680424434726603389771548145970515883867720509206609890271403361 = (5729506136096898102867704858828354940280790350504350256778527470961494269903690356110386115369206926631238514613601 : Int) * 701538914955888247398206317041257894122457456233992499491844271680424434726603389771548145970515883867720509206609890271403361 := rfl
  have hBridge19 : (q11EdgeS003G038082P07LogP5 * (q11EdgeS003G038082P07LogY ^ 2)) = q11EdgeS003G038082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P07LogY ^ 2) 5 q11EdgeS003G038082P07LogP5 q11EdgeS003G038082P07LogP6 q11EdgeS003G038082P07LogP5_exact hBridge19
def q11EdgeS003G038082P07LogPositive : QI := ⟨((498913396509 : Rat) / 1099511627776), ((124728349129 : Rat) / 274877906944)⟩
theorem q11EdgeS003G038082P07LogPositive_exact : logPos q11EdgeS003G038082P07LogArgument q11EdgeS003G038082P07LogK = q11EdgeS003G038082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082P07LogArgument q11EdgeS003G038082P07LogK q11EdgeS003G038082P07LogDown q11EdgeS003G038082P07LogUp q11EdgeS003G038082P07LogY q11EdgeS003G038082P07LogH0 q11EdgeS003G038082P07LogP6 q11EdgeS003G038082P07LogPositive
    q11EdgeS003G038082P07LogDown_exact q11EdgeS003G038082P07LogUp_exact q11EdgeS003G038082P07LogY_exact q11EdgeS003G038082P07LogH0_exact q11EdgeS003G038082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P07LogDown = N3.frac (13522435735) (17179869184) := rfl
  have hBridge5 : q11EdgeS003G038082P07LogUp = N3.frac (865435887041) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G038082P07LogY = N3.frac (-3657433449) (30702304919) := rfl
  have hBridge7 : q11EdgeS003G038082P07LogH0 = N3.frac (287897323155801074406850694445437525279850073575382147790817543741825881823723767177706949289910427182573772) (286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385) := rfl
  have hBridge8 : q11EdgeS003G038082P07LogP6 = N3.frac (5729506136096898102867704858828354940280790350504350256778527470961494269903690356110386115369206926631238514613601) (701538914955888247398206317041257894122457456233992499491844271680424434726603389771548145970515883867720509206609890271403361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt11 : (0 : Int) * 17179869184 < (13522435735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13522435734 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (30702304919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30702304918 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3657433449 : Int) * 1 < (0 : Int) * 30702304919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3657433448 rfl
  have hBridge16 : q11EdgeS003G038082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G038082P07LogY) = N3.frac (3657433449) (30702304919) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3657433449) (30702304919))
  have hInt18 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3657433449 : Int) * (287897323155801074406850694445437525279850073575382147790817543741825881823723767177706949289910427182573772 : Int) * (8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815 : Int) = (-1052965299587589087925753564613621710398306744799713690287597539537374600516008427812033723452665194591424143622899628 : Int) * 30702304919 * 286530287206075081605632089799321171445554134476953546555523873612780926022279325709270218261516050508338385 := rfl
  have hBridge22 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogH0) = N3.frac (-1052965299587589087925753564613621710398306744799713690287597539537374600516008427812033723452665194591424143622899628) (8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1052965299587589087925753564613621710398306744799713690287597539537374600516008427812033723452665194591424143622899628 : Int) * (8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815 : Int) = (-2105930599175178175851507129227243420796613489599427380575195079074749201032016855624067446905330389182848287245799256 : Int) * 1 * 8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogH0)) = N3.frac (-2105930599175178175851507129227243420796613489599427380575195079074749201032016855624067446905330389182848287245799256) (8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (701538914955888247398206317041257894122457456233992499491844271680424434726603389771548145970515883867720509206609890271403361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21538861679520090406108238759472685768663506746901135132157555382795867518314389673945076928275899850239548135131283621393757655463432759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3657433449 : Int) * (5729506136096898102867704858828354940280790350504350256778527470961494269903690356110386115369206926631238514613601 : Int) * (21538861679520090406108238759472685768663506746901135132157555382795867518314389673945076928275899850239548135131283621393757655463432759 : Int) = (20955287388411541426572986572538648308227360080091044649153525357259945333767591116976847714656510398063580631644859607739849 : Int) * 30702304919 * 701538914955888247398206317041257894122457456233992499491844271680424434726603389771548145970515883867720509206609890271403361 := rfl
  have hBridge32 : ((-q11EdgeS003G038082P07LogY) * q11EdgeS003G038082P07LogP6) = N3.frac (20955287388411541426572986572538648308227360080091044649153525357259945333767591116976847714656510398063580631644859607739849) (21538861679520090406108238759472685768663506746901135132157555382795867518314389673945076928275899850239548135131283621393757655463432759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (30702304919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3657433449 : Int) * (-3657433449 : Int) * (942631527339251596561 : Int) = (13376819433864035601 : Int) * 30702304919 * 30702304919 := rfl
  have hBridge37 : (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) = N3.frac (13376819433864035601) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G038082P07LogY ^ 2) = (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogY) := pow_two q11EdgeS003G038082P07LogY
  have hBridge39 : (q11EdgeS003G038082P07LogY ^ 2) = N3.frac (13376819433864035601) (942631527339251596561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 942631527339251596561 - (13376819433864035601 : Int) * 1) * (942631527339251596561 : Int) = (929254707905387560960 : Int) * 1 * 942631527339251596561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G038082P07LogY ^ 2)) = N3.frac (929254707905387560960) (942631527339251596561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (21538861679520090406108238759472685768663506746901135132157555382795867518314389673945076928275899850239548135131283621393757655463432759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (942631527339251596561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21233205168845989806554440264365296221004878557618291609819960883174503080909797722215532426969678086721632194490458188944574268036874240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (929254707905387560960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (20955287388411541426572986572538648308227360080091044649153525357259945333767591116976847714656510398063580631644859607739849 : Int) * 942631527339251596561 * (21233205168845989806554440264365296221004878557618291609819960883174503080909797722215532426969678086721632194490458188944574268036874240 : Int) = (20955287388411541426572986572538648308227360080091044649153525357259945333767591116976847714656510398063580631644859607739849 : Int) * 21538861679520090406108238759472685768663506746901135132157555382795867518314389673945076928275899850239548135131283621393757655463432759 * (929254707905387560960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G038082P07LogY) * q11EdgeS003G038082P07LogP6) / ((1 : Rat) - (q11EdgeS003G038082P07LogY ^ 2))) = N3.frac (20955287388411541426572986572538648308227360080091044649153525357259945333767591116976847714656510398063580631644859607739849) (21233205168845989806554440264365296221004878557618291609819960883174503080909797722215532426969678086721632194490458188944574268036874240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (21233205168845989806554440264365296221004878557618291609819960883174503080909797722215532426969678086721632194490458188944574268036874240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10616602584422994903277220132182648110502439278809145804909980441587251540454898861107766213484839043360816097245229094472287134018437120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (20955287388411541426572986572538648308227360080091044649153525357259945333767591116976847714656510398063580631644859607739849 : Int) * (10616602584422994903277220132182648110502439278809145804909980441587251540454898861107766213484839043360816097245229094472287134018437120 : Int) = (20955287388411541426572986572538648308227360080091044649153525357259945333767591116976847714656510398063580631644859607739849 : Int) * 1 * 21233205168845989806554440264365296221004878557618291609819960883174503080909797722215532426969678086721632194490458188944574268036874240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G038082P07LogY) * q11EdgeS003G038082P07LogP6) / ((1 : Rat) - (q11EdgeS003G038082P07LogY ^ 2)))) = N3.frac (20955287388411541426572986572538648308227360080091044649153525357259945333767591116976847714656510398063580631644859607739849) (10616602584422994903277220132182648110502439278809145804909980441587251540454898861107766213484839043360816097245229094472287134018437120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G038082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G038082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G038082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G038082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((865435887041 : Int) * 17179869184 - (13522435735 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge71 : (q11EdgeS003G038082P07LogUp - q11EdgeS003G038082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (865435887040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13522435735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 17179869184 * (865435887040 : Int) = (1 : Int) * 1099511627776 * (13522435735 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G038082P07LogUp - q11EdgeS003G038082P07LogDown) / q11EdgeS003G038082P07LogDown) = N3.frac (1) (865435887040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10616602584422994903277220132182648110502439278809145804909980441587251540454898861107766213484839043360816097245229094472287134018437120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2105930599175178175851507129227243420796613489599427380575195079074749201032016855624067446905330389182848287245799256 : Int) * 10616602584422994903277220132182648110502439278809145804909980441587251540454898861107766213484839043360816097245229094472287134018437120 - (20955287388411541426572986572538648308227360080091044649153525357259945333767591116976847714656510398063580631644859607739849 : Int) * 8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815) * (817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240 : Int) = (-195694592382168357750100957618455243194199498440655133274211038256491366894826259134509159846540590470674054868178255995665219829358232949 : Int) * 8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815 * 10616602584422994903277220132182648110502439278809145804909980441587251540454898861107766213484839043360816097245229094472287134018437120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P07LogY) * q11EdgeS003G038082P07LogP6) / ((1 : Rat) - (q11EdgeS003G038082P07LogY ^ 2))))) = N3.frac (-195694592382168357750100957618455243194199498440655133274211038256491366894826259134509159846540590470674054868178255995665219829358232949) (817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G038082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (77960815334374485736116976754957571459645063826399252603346681022855603085997315626649665683587322839620861004627479579388247425024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-195694592382168357750100957618455243194199498440655133274211038256491366894826259134509159846540590470674054868178255995665219829358232949 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240) * (77960815334374485736116976754957571459645063826399252603346681022855603085997315626649665683587322839620861004627479579388247425024000000000000000000000 : Int) = (35375428681729809983804953817114284531828843292808655383518433961154629783818410091086561296539220535187371159092908178870998951299863744070115186697883 : Int) * 817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P07LogY) * q11EdgeS003G038082P07LogP6) / ((1 : Rat) - (q11EdgeS003G038082P07LogY ^ 2))))) + ((q11EdgeS003G038082P07LogK : Rat) * L2.lo)) = N3.frac (35375428681729809983804953817114284531828843292808655383518433961154629783818410091086561296539220535187371159092908178870998951299863744070115186697883) (77960815334374485736116976754957571459645063826399252603346681022855603085997315626649665683587322839620861004627479579388247425024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10616602584422994903277220132182648110502439278809145804909980441587251540454898861107766213484839043360816097245229094472287134018437120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2105930599175178175851507129227243420796613489599427380575195079074749201032016855624067446905330389182848287245799256 : Int) * 10616602584422994903277220132182648110502439278809145804909980441587251540454898861107766213484839043360816097245229094472287134018437120 + (20955287388411541426572986572538648308227360080091044649153525357259945333767591116976847714656510398063580631644859607739849 : Int) * 8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815) * (817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240 : Int) = (-195694592378941243492285580238763003262028546601188119821877017380521723989808227553108950814526155922616952266876464578391911449766296203 : Int) * 8797140246329561744663924528749948124933679043632558364546156131443618126283201645315730186030747865919610048302015815 * 10616602584422994903277220132182648110502439278809145804909980441587251540454898861107766213484839043360816097245229094472287134018437120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P07LogY) * q11EdgeS003G038082P07LogP6) / ((1 : Rat) - (q11EdgeS003G038082P07LogY ^ 2))))) = N3.frac (-195694592378941243492285580238763003262028546601188119821877017380521723989808227553108950814526155922616952266876464578391911449766296203) (817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (865435887040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-195694592378941243492285580238763003262028546601188119821877017380521723989808227553108950814526155922616952266876464578391911449766296203 : Int) * 865435887040 + (1 : Int) * 817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240) * (817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240 : Int) = (-195694592377996657750877808945479396802978715627230952980342957500108299328131722125101472087006044604032900813512801625328657993358801547 : Int) * 817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240 * 865435887040 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P07LogY) * q11EdgeS003G038082P07LogP6) / ((1 : Rat) - (q11EdgeS003G038082P07LogY ^ 2))))) + ((q11EdgeS003G038082P07LogUp - q11EdgeS003G038082P07LogDown) / q11EdgeS003G038082P07LogDown)) = N3.frac (-195694592377996657750877808945479396802978715627230952980342957500108299328131722125101472087006044604032900813512801625328657993358801547) (817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G038082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (77960815334374485736116976754957571459645063826399252603346681022855603085997315626649665683587322839620861004627479579388247425024000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-195694592377996657750877808945479396802978715627230952980342957500108299328131722125101472087006044604032900813512801625328657993358801547 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240) * (77960815334374485736116976754957571459645063826399252603346681022855603085997315626649665683587322839620861004627479579388247425024000000000000000000000 : Int) = (35375428682127654298384023629123754231571458874664643332734968440377058276714738588344738684553973216819074731662162765727397025973260240106107438029157 : Int) * 817478399000570607552345950178063904508687824468304226978068494002218368615027212305297998438332606338782839487882640274366109319419658240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P07LogY) * q11EdgeS003G038082P07LogP6) / ((1 : Rat) - (q11EdgeS003G038082P07LogY ^ 2))))) + ((q11EdgeS003G038082P07LogUp - q11EdgeS003G038082P07LogDown) / q11EdgeS003G038082P07LogDown)) + ((q11EdgeS003G038082P07LogK : Rat) * L2.hi)) = N3.frac (35375428682127654298384023629123754231571458874664643332734968440377058276714738588344738684553973216819074731662162765727397025973260240106107438029157) (77960815334374485736116976754957571459645063826399252603346681022855603085997315626649665683587322839620861004627479579388247425024000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (77960815334374485736116976754957571459645063826399252603346681022855603085997315626649665683587322839620861004627479579388247425024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (498913396509 : Int) * 77960815334374485736116976754957571459645063826399252603346681022855603085997315626649665683587322839620861004627479579388247425024000000000000000000000 ≤ (35375428681729809983804953817114284531828843292808655383518433961154629783818410091086561296539220535187371159092908178870998951299863744070115186697883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38835987160267003795348611495149949878321419799425717186383352148328307098602977248346872660557906662833532139526595647304975488322216402007479663198208 rfl
  have hInt115 : (35375428681729809983804953817114284531828843292808655383518433961154629783818410091086561296539220535187371159092908178870998951299863744070115186697883 : Int) * 1099511627776 < ((498913396509 : Int)+1) * 77960815334374485736116976754957571459645063826399252603346681022855603085997315626649665683587322839620861004627479579388247425024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39124828174107481940768365259807621581323644026973535416963328874527295987394338378302793023029416176787328865100883932083271936701783597992520336801791 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P07LogY) * q11EdgeS003G038082P07LogP6) / ((1 : Rat) - (q11EdgeS003G038082P07LogY ^ 2))))) + ((q11EdgeS003G038082P07LogK : Rat) * L2.lo))) = N3.frac (498913396509) 1099511627776 := root129_rdn_cert (498913396509 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (77960815334374485736116976754957571459645063826399252603346681022855603085997315626649665683587322839620861004627479579388247425024000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((498913396516 : Int)-1) * 77960815334374485736116976754957571459645063826399252603346681022855603085997315626649665683587322839620861004627479579388247425024000000000000000000000 < (35375428682127654298384023629123754231571458874664643332734968440377058276714738588344738684553973216819074731662162765727397025973260240106107438029157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8505545078280146641121094055957747762749718096742050709784069003399287416973656311505552641969460428644019397194340015354071857366788146579458419064831 rfl
  have hInt119 : (35375428682127654298384023629123754231571458874664643332734968440377058276714738588344738684553973216819074731662162765727397025973260240106107438029157 : Int) * 1099511627776 ≤ (498913396516 : Int) * 77960815334374485736116976754957571459645063826399252603346681022855603085997315626649665683587322839620861004627479579388247425024000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69455270256094339094995882698999823696895345729657201893562612019456315669023659315144113041617862410976841607433139564034175567657211853420541580935168 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P07LogY) * q11EdgeS003G038082P07LogP6) / ((1 : Rat) - (q11EdgeS003G038082P07LogY ^ 2))))) + ((q11EdgeS003G038082P07LogUp - q11EdgeS003G038082P07LogDown) / q11EdgeS003G038082P07LogDown)) + ((q11EdgeS003G038082P07LogK : Rat) * L2.hi))) = N3.frac (498913396516) 1099511627776 := root129_rup_cert (498913396516 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G038082P07LogPositive.lo = N3.frac (498913396509) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G038082P07LogPositive.hi = N3.frac (124728349129) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (498913396509 : Int) * 1099511627776 = (498913396509 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P07LogY) * q11EdgeS003G038082P07LogP6) / ((1 : Rat) - (q11EdgeS003G038082P07LogY ^ 2))))) + ((q11EdgeS003G038082P07LogK : Rat) * L2.lo))) = q11EdgeS003G038082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (498913396516 : Int) * 274877906944 = (124728349129 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G038082P07LogY * q11EdgeS003G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P07LogY) * q11EdgeS003G038082P07LogP6) / ((1 : Rat) - (q11EdgeS003G038082P07LogY ^ 2))))) + ((q11EdgeS003G038082P07LogUp - q11EdgeS003G038082P07LogDown) / q11EdgeS003G038082P07LogDown)) + ((q11EdgeS003G038082P07LogK : Rat) * L2.hi))) = q11EdgeS003G038082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G038082P07LogValue : QI := ⟨((498913396509 : Rat) / 1099511627776), ((124728349129 : Rat) / 274877906944)⟩
theorem q11EdgeS003G038082P07LogValue_exact : logI q11EdgeS003G038082P07LogArgument = q11EdgeS003G038082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082P07LogArgument q11EdgeS003G038082P07LogK q11EdgeS003G038082P07LogPositive q11EdgeS003G038082P07LogValue q11EdgeS003G038082P07LogK_exact q11EdgeS003G038082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P07LogArgument = N3.frac (688264375610117850344505301664898676481849) (437210136128886592846216504359255844140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (437210136128886592846216504359255844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 437210136128886592846216504359255844140624 rfl
  have hInt7 : (0 : Int) * 437210136128886592846216504359255844140625 < (688264375610117850344505301664898676481849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 688264375610117850344505301664898676481848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P07LogPositive.lo = N3.frac (498913396509) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G038082P07LogPositive.hi = N3.frac (124728349129) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G038082P07LogValue.lo = N3.frac (498913396509) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G038082P07LogValue.hi = N3.frac (124728349129) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (498913396509 : Int) * 1099511627776 = (498913396509 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G038082P07LogPositive.lo = q11EdgeS003G038082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (124728349129 : Int) * 274877906944 = (124728349129 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G038082P07LogPositive.hi = q11EdgeS003G038082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082P07AtanMagnitude : Rat := ((754688945678444913707 : Rat) / 344541682356250000000)
def q11EdgeS003G038082P07AtanReduced : Rat := ((344541682356250000000 : Rat) / 754688945678444913707)
def q11EdgeS003G038082P07AtanRatio : Rat := ((-65605580965944913707 : Rat) / 1853919573713139827414)
def q11EdgeS003G038082P07AtanDown : Rat := ((-38908968945 : Rat) / 1099511627776)
def q11EdgeS003G038082P07AtanUp : Rat := ((-2431810559 : Rat) / 68719476736)
def q11EdgeS003G038082P07AtanIndex : Nat := 2
theorem q11EdgeS003G038082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082P07AtanArgument = q11EdgeS003G038082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082P07AtanArgument = N3.frac (754688945678444913707) (344541682356250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (344541682356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344541682356249999999 rfl
  have hInt5 : (0 : Int) * 344541682356250000000 ≤ (754688945678444913707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 754688945678444913707 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082P07AtanMagnitude = N3.frac (754688945678444913707) (344541682356250000000) := rfl
  have hInt8 : (344541682356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (344541682356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (754688945678444913707 : Int) * 344541682356250000000 = (754688945678444913707 : Int) * 344541682356250000000 := rfl
  have hBridge11 : q11EdgeS003G038082P07AtanArgument = q11EdgeS003G038082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082P07AtanMagnitude = q11EdgeS003G038082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G038082P07AtanMagnitude = N3.frac (754688945678444913707) (344541682356250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (344541682356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344541682356249999999 rfl
  have hInt5 : (1 : Int) * 344541682356250000000 < (754688945678444913707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410147263322194913706 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (344541682356250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (754688945678444913707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (754688945678444913707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 344541682356250000000 * (754688945678444913707 : Int) = (344541682356250000000 : Int) * 1 * (754688945678444913707 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082P07AtanMagnitude) = N3.frac (344541682356250000000) (754688945678444913707) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082P07AtanReduced = N3.frac (344541682356250000000) (754688945678444913707) := rfl
  have hInt14 : (754688945678444913707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (754688945678444913707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (344541682356250000000 : Int) * 754688945678444913707 = (344541682356250000000 : Int) * 754688945678444913707 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082P07AtanMagnitude) = q11EdgeS003G038082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082P07AtanIndex_exact : atIdx q11EdgeS003G038082P07AtanReduced = q11EdgeS003G038082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G038082P07AtanReduced = N3.frac (344541682356250000000) (754688945678444913707) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (754688945678444913707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754688945678444913706 rfl
  have hInt12 : (1 : Int) * 754688945678444913707 ≤ (344541682356250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2001644513171555086293 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (754688945678444913707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754688945678444913706 rfl
  have hInt24 : (3 : Int) * 754688945678444913707 ≤ (344541682356250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 492266621814665258879 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082P07AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (754688945678444913707 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754688945678444913706 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (344541682356250000000 : Int) * 8 < (5 : Int) * 754688945678444913707 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017111269542224568534 rfl
  have hBridge37 : q11EdgeS003G038082P07AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G038082P07AtanIndex]
theorem q11EdgeS003G038082P07AtanRatio_exact : (q11EdgeS003G038082P07AtanReduced - (q11EdgeS003G038082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082P07AtanReduced * ((q11EdgeS003G038082P07AtanIndex : Rat) / 4)) = q11EdgeS003G038082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G038082P07AtanReduced = N3.frac (344541682356250000000) (754688945678444913707) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G038082P07AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G038082P07AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G038082P07AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (754688945678444913707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1509377891356889827414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((344541682356250000000 : Int) * 2 - (1 : Int) * 754688945678444913707) * (1509377891356889827414 : Int) = (-65605580965944913707 : Int) * 754688945678444913707 * 2 := rfl
  have hBridge16 : (q11EdgeS003G038082P07AtanReduced - ((q11EdgeS003G038082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-65605580965944913707) (1509377891356889827414) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (754688945678444913707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (754688945678444913707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (344541682356250000000 : Int) * (1 : Int) * (754688945678444913707 : Int) = (172270841178125000000 : Int) * 754688945678444913707 * 2 := rfl
  have hBridge22 : (q11EdgeS003G038082P07AtanReduced * ((q11EdgeS003G038082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (172270841178125000000) (754688945678444913707) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (754688945678444913707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (754688945678444913707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 754688945678444913707 + (172270841178125000000 : Int) * 1) * (754688945678444913707 : Int) = (926959786856569913707 : Int) * 1 * 754688945678444913707 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082P07AtanReduced * ((q11EdgeS003G038082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (926959786856569913707) (754688945678444913707) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1509377891356889827414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (754688945678444913707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1853919573713139827414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (926959786856569913707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-65605580965944913707 : Int) * 754688945678444913707 * (1853919573713139827414 : Int) = (-65605580965944913707 : Int) * 1509377891356889827414 * (926959786856569913707 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P07AtanReduced - ((q11EdgeS003G038082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P07AtanReduced * ((q11EdgeS003G038082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-65605580965944913707) (1853919573713139827414) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082P07AtanRatio = N3.frac (-65605580965944913707) (1853919573713139827414) := rfl
  have hInt35 : (1853919573713139827414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1853919573713139827414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-65605580965944913707 : Int) * 1853919573713139827414 = (-65605580965944913707 : Int) * 1853919573713139827414 := rfl
  have hBridge38 : ((q11EdgeS003G038082P07AtanReduced - ((q11EdgeS003G038082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P07AtanReduced * ((q11EdgeS003G038082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082P07AtanDown_exact : rdn q11EdgeS003G038082P07AtanRatio = q11EdgeS003G038082P07AtanDown := by
  have hBridge1 : q11EdgeS003G038082P07AtanRatio = N3.frac (-65605580965944913707) (1853919573713139827414) := rfl
  have hInt2 : 0 < (1853919573713139827414 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-38908968945 : Int) * 1853919573713139827414 ≤ (-65605580965944913707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1075941391362561332598 rfl
  have hInt4 : (-65605580965944913707 : Int) * 1099511627776 < ((-38908968945 : Int)+1) * 1853919573713139827414 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 777978182350578494815 rfl
  have hBridge5 : (rdn q11EdgeS003G038082P07AtanRatio) = N3.frac (-38908968945) 1099511627776 := root129_rdn_cert (-38908968945 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-38908968945 : Int) * 1099511627776 = (-38908968945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082P07AtanRatio) = q11EdgeS003G038082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082P07AtanUp_exact : rup q11EdgeS003G038082P07AtanRatio = q11EdgeS003G038082P07AtanUp := by
  have hBridge1 : q11EdgeS003G038082P07AtanRatio = N3.frac (-65605580965944913707) (1853919573713139827414) := rfl
  have hInt2 : 0 < (1853919573713139827414 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-38908968944 : Int)-1) * 1853919573713139827414 < (-65605580965944913707 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1075941391362561332597 rfl
  have hInt4 : (-65605580965944913707 : Int) * 1099511627776 ≤ (-38908968944 : Int) * 1853919573713139827414 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 777978182350578494816 rfl
  have hBridge5 : (rup q11EdgeS003G038082P07AtanRatio) = N3.frac (-38908968944) 1099511627776 := root129_rup_cert (-38908968944 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P07AtanUp = N3.frac (-2431810559) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-38908968944 : Int) * 68719476736 = (-2431810559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082P07AtanRatio) = q11EdgeS003G038082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082P07AtanH0 : Rat := ((2581172791399264686973017490702040047120956752330923693489131814774075464126491188966146045861751330019574338777601872701 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G038082P07AtanH1 : Rat := ((2134383563884427663844862743042941586456689659012154260147301279755261142492499637115377527302761 : Rat) / (3 * 2 ^ 320))
def q11EdgeS003G038082P07AtanH2 : Rat := ((1765268189066370465400309197353510108191898763543132174264154410064844401 : Rat) / (5 * 2 ^ 240))
def q11EdgeS003G038082P07AtanH3 : Rat := ((1460079605141306220559856572343081219105661710901 : Rat) / (7 * 2 ^ 160))
def q11EdgeS003G038082P07AtanH4 : Rat := ((1207687167725604922913701 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G038082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P07AtanP1 : Rat := ((1513907864362974413025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G038082P07AtanP2 : Rat := ((2291917021780062132750413481710843289650625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G038082P07AtanP3 : Rat := ((3469751203740202576862087112496776792623750915853695666699390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G038082P07AtanP4 : Rat := ((5252883634725189800584965337993031577040728403195160281634731742592572351234562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G038082P07AtanP5 : Rat := ((7952381845194030672001175100404113076880271946101964335775483998388479472243849209633968974317056650390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G038082P07AtanP6 : Rat := ((12039173415856584772609753302146249199213708670038691361616776705144072712532871426455023138284106155913660797296209746337890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G038082P07AtanH6_exact : hsum (-q11EdgeS003G038082P07AtanDown ^ 2) 6 0 = q11EdgeS003G038082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38908968945 : Int) * (-38908968945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07AtanDown ^ 2) = (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) := pow_two q11EdgeS003G038082P07AtanDown
  have hBridge8 : (q11EdgeS003G038082P07AtanDown ^ 2) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P07AtanDown ^ 2)) = N3.frac (-1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082P07AtanH5_exact : hsum (-q11EdgeS003G038082P07AtanDown ^ 2) 5 1 = q11EdgeS003G038082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38908968945 : Int) * (-38908968945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07AtanDown ^ 2) = (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) := pow_two q11EdgeS003G038082P07AtanDown
  have hBridge8 : (q11EdgeS003G038082P07AtanDown ^ 2) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P07AtanDown ^ 2)) = N3.frac (-1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1513907864362974413025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH6)) = q11EdgeS003G038082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P07AtanDown ^ 2) 5 0 q11EdgeS003G038082P07AtanH6 q11EdgeS003G038082P07AtanH5 q11EdgeS003G038082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_57b6c7f1817bf54b : q11EdgeS003G038082P07AtanH4 = N3.frac (1207687167725604922913701) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanH4_exact : hsum (-q11EdgeS003G038082P07AtanDown ^ 2) 4 2 = q11EdgeS003G038082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38908968945 : Int) * (-38908968945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07AtanDown ^ 2) = (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) := pow_two q11EdgeS003G038082P07AtanDown
  have hBridge8 : (q11EdgeS003G038082P07AtanDown ^ 2) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P07AtanDown ^ 2)) = N3.frac (-1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P07AtanH4 = N3.frac (1207687167725604922913701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_57b6c7f1817bf54b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1513907864362974413025 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-137627987669361310275 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH5) = N3.frac (-137627987669361310275) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-137627987669361310275 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207687167725604922913701 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH5)) = N3.frac (1207687167725604922913701) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207687167725604922913701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207687167725604922913701 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH5)) = q11EdgeS003G038082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P07AtanDown ^ 2) 4 1 q11EdgeS003G038082P07AtanH5 q11EdgeS003G038082P07AtanH4 q11EdgeS003G038082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_55b046b058c4b609 : q11EdgeS003G038082P07AtanH3 = N3.frac (1460079605141306220559856572343081219105661710901) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanH3_exact : hsum (-q11EdgeS003G038082P07AtanDown ^ 2) 3 3 = q11EdgeS003G038082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38908968945 : Int) * (-38908968945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07AtanDown ^ 2) = (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) := pow_two q11EdgeS003G038082P07AtanDown
  have hBridge8 : (q11EdgeS003G038082P07AtanDown ^ 2) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P07AtanDown ^ 2)) = N3.frac (-1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P07AtanH3 = N3.frac (1460079605141306220559856572343081219105661710901) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_55b046b058c4b609
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P07AtanH4 = N3.frac (1207687167725604922913701) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_57b6c7f1817bf54b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1513907864362974413025 : Int) * (1207687167725604922913701 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-203147455656671091975465767600257221467261725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH4) = N3.frac (-203147455656671091975465767600257221467261725) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-203147455656671091975465767600257221467261725 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1460079605141306220559856572343081219105661710901 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH4)) = N3.frac (1460079605141306220559856572343081219105661710901) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1460079605141306220559856572343081219105661710901 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1460079605141306220559856572343081219105661710901 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH4)) = q11EdgeS003G038082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P07AtanDown ^ 2) 3 2 q11EdgeS003G038082P07AtanH4 q11EdgeS003G038082P07AtanH3 q11EdgeS003G038082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_96807d10c0deba4d : q11EdgeS003G038082P07AtanH2 = N3.frac (1765268189066370465400309197353510108191898763543132174264154410064844401) (((5 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanH2_exact : hsum (-q11EdgeS003G038082P07AtanDown ^ 2) 2 4 = q11EdgeS003G038082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38908968945 : Int) * (-38908968945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07AtanDown ^ 2) = (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) := pow_two q11EdgeS003G038082P07AtanDown
  have hBridge8 : (q11EdgeS003G038082P07AtanDown ^ 2) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P07AtanDown ^ 2)) = N3.frac (-1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P07AtanH2 = N3.frac (1765268189066370465400309197353510108191898763543132174264154410064844401) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_96807d10c0deba4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P07AtanH3 = N3.frac (1460079605141306220559856572343081219105661710901) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_55b046b058c4b609
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1513907864362974413025 : Int) * (1460079605141306220559856572343081219105661710901 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (-315775142402772836597660677881681527117026666497356771490358245555075 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH3) = N3.frac (-315775142402772836597660677881681527117026666497356771490358245555075) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 240 : Nat) : Int) + (-315775142402772836597660677881681527117026666497356771490358245555075 : Int) * 5) * (((5 * 2 ^ 240 : Nat) : Int) : Int) = (1765268189066370465400309197353510108191898763543132174264154410064844401 : Int) * 5 * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH3)) = N3.frac (1765268189066370465400309197353510108191898763543132174264154410064844401) (((5 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (1765268189066370465400309197353510108191898763543132174264154410064844401 : Int) * ((5 * 2 ^ 240 : Nat) : Int) = (1765268189066370465400309197353510108191898763543132174264154410064844401 : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH3)) = q11EdgeS003G038082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P07AtanDown ^ 2) 2 3 q11EdgeS003G038082P07AtanH3 q11EdgeS003G038082P07AtanH2 q11EdgeS003G038082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_33d384c9431f27d6 : q11EdgeS003G038082P07AtanH1 = N3.frac (2134383563884427663844862743042941586456689659012154260147301279755261142492499637115377527302761) (((3 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanH1_exact : hsum (-q11EdgeS003G038082P07AtanDown ^ 2) 1 5 = q11EdgeS003G038082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38908968945 : Int) * (-38908968945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07AtanDown ^ 2) = (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) := pow_two q11EdgeS003G038082P07AtanDown
  have hBridge8 : (q11EdgeS003G038082P07AtanDown ^ 2) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P07AtanDown ^ 2)) = N3.frac (-1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P07AtanH1 = N3.frac (2134383563884427663844862743042941586456689659012154260147301279755261142492499637115377527302761) (((3 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33d384c9431f27d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P07AtanH2 = N3.frac (1765268189066370465400309197353510108191898763543132174264154410064844401) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_96807d10c0deba4d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1513907864362974413025 : Int) * (1765268189066370465400309197353510108191898763543132174264154410064844401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (-534490678827472850052987708870176048671621114832836599913442688986194429380304302528186544605 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH2) = N3.frac (-534490678827472850052987708870176048671621114832836599913442688986194429380304302528186544605) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((3 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 320 : Nat) : Int) + (-534490678827472850052987708870176048671621114832836599913442688986194429380304302528186544605 : Int) * 3) * (((3 * 2 ^ 320 : Nat) : Int) : Int) = (2134383563884427663844862743042941586456689659012154260147301279755261142492499637115377527302761 : Int) * 3 * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH2)) = N3.frac (2134383563884427663844862743042941586456689659012154260147301279755261142492499637115377527302761) (((3 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt31 : (((3 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt32 : (2134383563884427663844862743042941586456689659012154260147301279755261142492499637115377527302761 : Int) * ((3 * 2 ^ 320 : Nat) : Int) = (2134383563884427663844862743042941586456689659012154260147301279755261142492499637115377527302761 : Int) * ((3 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH2)) = q11EdgeS003G038082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P07AtanDown ^ 2) 1 4 q11EdgeS003G038082P07AtanH2 q11EdgeS003G038082P07AtanH1 q11EdgeS003G038082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_124873c0e45bed8f : q11EdgeS003G038082P07AtanH0 = N3.frac (2581172791399264686973017490702040047120956752330923693489131814774075464126491188966146045861751330019574338777601872701) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanH0_exact : hsum (-q11EdgeS003G038082P07AtanDown ^ 2) 0 6 = q11EdgeS003G038082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-38908968945 : Int) * (-38908968945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P07AtanDown ^ 2) = (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) := pow_two q11EdgeS003G038082P07AtanDown
  have hBridge8 : (q11EdgeS003G038082P07AtanDown ^ 2) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P07AtanDown ^ 2)) = N3.frac (-1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P07AtanH0 = N3.frac (2581172791399264686973017490702040047120956752330923693489131814774075464126491188966146045861751330019574338777601872701) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_124873c0e45bed8f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P07AtanH1 = N3.frac (2134383563884427663844862743042941586456689659012154260147301279755261142492499637115377527302761) (((3 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_33d384c9431f27d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 2)
  have hInt22 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1513907864362974413025 : Int) * (2134383563884427663844862743042941586456689659012154260147301279755261142492499637115377527302761 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (-1077086687643902682901681300971827208749040498299819341527541766572157890350005663499307418386501416328833195145620675 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH1) = N3.frac (-1077086687643902682901681300971827208749040498299819341527541766572157890350005663499307418386501416328833195145620675) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 400 : Nat) : Int) + (-1077086687643902682901681300971827208749040498299819341527541766572157890350005663499307418386501416328833195145620675 : Int) * 1) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2581172791399264686973017490702040047120956752330923693489131814774075464126491188966146045861751330019574338777601872701 : Int) * 1 * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH1)) = N3.frac (2581172791399264686973017490702040047120956752330923693489131814774075464126491188966146045861751330019574338777601872701) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (2581172791399264686973017490702040047120956752330923693489131814774075464126491188966146045861751330019574338777601872701 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2581172791399264686973017490702040047120956752330923693489131814774075464126491188966146045861751330019574338777601872701 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P07AtanDown ^ 2)) * q11EdgeS003G038082P07AtanH1)) = q11EdgeS003G038082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P07AtanDown ^ 2) 0 5 q11EdgeS003G038082P07AtanH1 q11EdgeS003G038082P07AtanH0 q11EdgeS003G038082P07AtanH1_exact hBridge33
theorem q11EdgeS003G038082P07AtanP0_exact : (q11EdgeS003G038082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G038082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eb532500f7e75117 : q11EdgeS003G038082P07AtanP1 = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanP1_exact : (q11EdgeS003G038082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G038082P07AtanP1 = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb532500f7e75117
  have hBridge2 : q11EdgeS003G038082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38908968945 : Int) * (-38908968945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P07AtanDown ^ 2) = (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) := pow_two q11EdgeS003G038082P07AtanDown
  have hBridge10 : (q11EdgeS003G038082P07AtanDown ^ 2) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1513907864362974413025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P07AtanP0 * (q11EdgeS003G038082P07AtanDown ^ 2)) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1513907864362974413025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1513907864362974413025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P07AtanP0 * (q11EdgeS003G038082P07AtanDown ^ 2)) = q11EdgeS003G038082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P07AtanDown ^ 2) 0 q11EdgeS003G038082P07AtanP0 q11EdgeS003G038082P07AtanP1 q11EdgeS003G038082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_30976aee219971d5 : q11EdgeS003G038082P07AtanP2 = N3.frac (2291917021780062132750413481710843289650625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanP2_exact : (q11EdgeS003G038082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G038082P07AtanP2 = N3.frac (2291917021780062132750413481710843289650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30976aee219971d5
  have hBridge2 : q11EdgeS003G038082P07AtanP1 = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb532500f7e75117
  have hBridge3 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38908968945 : Int) * (-38908968945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P07AtanDown ^ 2) = (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) := pow_two q11EdgeS003G038082P07AtanDown
  have hBridge10 : (q11EdgeS003G038082P07AtanDown ^ 2) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1513907864362974413025 : Int) * (1513907864362974413025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2291917021780062132750413481710843289650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P07AtanP1 * (q11EdgeS003G038082P07AtanDown ^ 2)) = N3.frac (2291917021780062132750413481710843289650625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2291917021780062132750413481710843289650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2291917021780062132750413481710843289650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P07AtanP1 * (q11EdgeS003G038082P07AtanDown ^ 2)) = q11EdgeS003G038082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P07AtanDown ^ 2) 1 q11EdgeS003G038082P07AtanP1 q11EdgeS003G038082P07AtanP2 q11EdgeS003G038082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_8d3ee7fe4399b485 : q11EdgeS003G038082P07AtanP3 = N3.frac (3469751203740202576862087112496776792623750915853695666699390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanP3_exact : (q11EdgeS003G038082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G038082P07AtanP3 = N3.frac (3469751203740202576862087112496776792623750915853695666699390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d3ee7fe4399b485
  have hBridge2 : q11EdgeS003G038082P07AtanP2 = N3.frac (2291917021780062132750413481710843289650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_30976aee219971d5
  have hBridge3 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38908968945 : Int) * (-38908968945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P07AtanDown ^ 2) = (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) := pow_two q11EdgeS003G038082P07AtanDown
  have hBridge10 : (q11EdgeS003G038082P07AtanDown ^ 2) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2291917021780062132750413481710843289650625 : Int) * (1513907864362974413025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3469751203740202576862087112496776792623750915853695666699390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P07AtanP2 * (q11EdgeS003G038082P07AtanDown ^ 2)) = N3.frac (3469751203740202576862087112496776792623750915853695666699390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3469751203740202576862087112496776792623750915853695666699390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3469751203740202576862087112496776792623750915853695666699390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P07AtanP2 * (q11EdgeS003G038082P07AtanDown ^ 2)) = q11EdgeS003G038082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P07AtanDown ^ 2) 2 q11EdgeS003G038082P07AtanP2 q11EdgeS003G038082P07AtanP3 q11EdgeS003G038082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5062966ccfa1c8c5 : q11EdgeS003G038082P07AtanP4 = N3.frac (5252883634725189800584965337993031577040728403195160281634731742592572351234562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanP4_exact : (q11EdgeS003G038082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G038082P07AtanP4 = N3.frac (5252883634725189800584965337993031577040728403195160281634731742592572351234562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5062966ccfa1c8c5
  have hBridge2 : q11EdgeS003G038082P07AtanP3 = N3.frac (3469751203740202576862087112496776792623750915853695666699390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8d3ee7fe4399b485
  have hBridge3 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38908968945 : Int) * (-38908968945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P07AtanDown ^ 2) = (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) := pow_two q11EdgeS003G038082P07AtanDown
  have hBridge10 : (q11EdgeS003G038082P07AtanDown ^ 2) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3469751203740202576862087112496776792623750915853695666699390625 : Int) * (1513907864362974413025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5252883634725189800584965337993031577040728403195160281634731742592572351234562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P07AtanP3 * (q11EdgeS003G038082P07AtanDown ^ 2)) = N3.frac (5252883634725189800584965337993031577040728403195160281634731742592572351234562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5252883634725189800584965337993031577040728403195160281634731742592572351234562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5252883634725189800584965337993031577040728403195160281634731742592572351234562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P07AtanP3 * (q11EdgeS003G038082P07AtanDown ^ 2)) = q11EdgeS003G038082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P07AtanDown ^ 2) 3 q11EdgeS003G038082P07AtanP3 q11EdgeS003G038082P07AtanP4 q11EdgeS003G038082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a95f518d6db0e94b : q11EdgeS003G038082P07AtanP5 = N3.frac (7952381845194030672001175100404113076880271946101964335775483998388479472243849209633968974317056650390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanP5_exact : (q11EdgeS003G038082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G038082P07AtanP5 = N3.frac (7952381845194030672001175100404113076880271946101964335775483998388479472243849209633968974317056650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a95f518d6db0e94b
  have hBridge2 : q11EdgeS003G038082P07AtanP4 = N3.frac (5252883634725189800584965337993031577040728403195160281634731742592572351234562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5062966ccfa1c8c5
  have hBridge3 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38908968945 : Int) * (-38908968945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P07AtanDown ^ 2) = (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) := pow_two q11EdgeS003G038082P07AtanDown
  have hBridge10 : (q11EdgeS003G038082P07AtanDown ^ 2) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5252883634725189800584965337993031577040728403195160281634731742592572351234562890625 : Int) * (1513907864362974413025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7952381845194030672001175100404113076880271946101964335775483998388479472243849209633968974317056650390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P07AtanP4 * (q11EdgeS003G038082P07AtanDown ^ 2)) = N3.frac (7952381845194030672001175100404113076880271946101964335775483998388479472243849209633968974317056650390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7952381845194030672001175100404113076880271946101964335775483998388479472243849209633968974317056650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7952381845194030672001175100404113076880271946101964335775483998388479472243849209633968974317056650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P07AtanP4 * (q11EdgeS003G038082P07AtanDown ^ 2)) = q11EdgeS003G038082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P07AtanDown ^ 2) 4 q11EdgeS003G038082P07AtanP4 q11EdgeS003G038082P07AtanP5 q11EdgeS003G038082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_af4798f64b65e389 : q11EdgeS003G038082P07AtanP6 = N3.frac (12039173415856584772609753302146249199213708670038691361616776705144072712532871426455023138284106155913660797296209746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanP6_exact : (q11EdgeS003G038082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G038082P07AtanP6 = N3.frac (12039173415856584772609753302146249199213708670038691361616776705144072712532871426455023138284106155913660797296209746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_af4798f64b65e389
  have hBridge2 : q11EdgeS003G038082P07AtanP5 = N3.frac (7952381845194030672001175100404113076880271946101964335775483998388479472243849209633968974317056650390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a95f518d6db0e94b
  have hBridge3 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-38908968945 : Int) * (-38908968945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1513907864362974413025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P07AtanDown ^ 2) = (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanDown) := pow_two q11EdgeS003G038082P07AtanDown
  have hBridge10 : (q11EdgeS003G038082P07AtanDown ^ 2) = N3.frac (1513907864362974413025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7952381845194030672001175100404113076880271946101964335775483998388479472243849209633968974317056650390625 : Int) * (1513907864362974413025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12039173415856584772609753302146249199213708670038691361616776705144072712532871426455023138284106155913660797296209746337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P07AtanP5 * (q11EdgeS003G038082P07AtanDown ^ 2)) = N3.frac (12039173415856584772609753302146249199213708670038691361616776705144072712532871426455023138284106155913660797296209746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12039173415856584772609753302146249199213708670038691361616776705144072712532871426455023138284106155913660797296209746337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12039173415856584772609753302146249199213708670038691361616776705144072712532871426455023138284106155913660797296209746337890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P07AtanP5 * (q11EdgeS003G038082P07AtanDown ^ 2)) = q11EdgeS003G038082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P07AtanDown ^ 2) 5 q11EdgeS003G038082P07AtanP5 q11EdgeS003G038082P07AtanP6 q11EdgeS003G038082P07AtanP5_exact hBridge19
def q11EdgeS003G038082P07AtanSeries : QI := ⟨((-1578373593330961809832304459193145374277952534596253461234461114252033347524017547224394339183475230798046635694386990195783360598505524114776539310260628785 : Rat) / (13 * 2 ^ 520)), ((-1578373593290379077741332911063117755308175816946882461498941871169238918773713854996837092276384438210988546615803786076149162374340370458011163991415575247 : Rat) / (13 * 2 ^ 520))⟩
def q11EdgeS003G038082P07AtanShifted : QI := ⟨((9112421057572028586448875753081012184211780600718207747662210348996878124569663344455530081321804293048293299681484204398443625112503688944720966135506044399297441878372891 : Rat) / (6198883056640625 * 2 ^ 520)), ((1822484211518275988222506085991499657274366682357863509185130150828669249211205132185351095075927741403643523860598241896590372995390616942577946835885237097440448762322017 : Rat) / (1239776611328125 * 2 ^ 520))⟩
def q11EdgeS003G038082P07AtanPositive : QI := ⟨((4861894714444349388393069275585815914711039613149186002470795484574683464839213815176439943221298045461198272964178985927429602606263667446196590531680403348009744522568607 : Rat) / (1239776611328125 * 2 ^ 520)), ((24309473572241098296735386249562190286490679541963936783064458694516285051340638361816549458547476564309621962442993819829060070129913435306951281540063433102186701692734949 : Rat) / (6198883056640625 * 2 ^ 520))⟩
def q11EdgeS003G038082P07AtanValue : QI := ⟨((39256738389 : Rat) / 34359738368), ((628107814225 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1ae86d0bc89ba972 : q11EdgeS003G038082P07AtanSeries.lo = N3.frac (-1578373593330961809832304459193145374277952534596253461234461114252033347524017547224394339183475230798046635694386990195783360598505524114776539310260628785) (((13 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dc8bf6669a7a45eb : q11EdgeS003G038082P07AtanSeries.hi = N3.frac (-1578373593290379077741332911063117755308175816946882461498941871169238918773713854996837092276384438210988546615803786076149162374340370458011163991415575247) (((13 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanSeries_exact : atser q11EdgeS003G038082P07AtanRatio = q11EdgeS003G038082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082P07AtanRatio q11EdgeS003G038082P07AtanDown q11EdgeS003G038082P07AtanUp q11EdgeS003G038082P07AtanH0 q11EdgeS003G038082P07AtanP6 q11EdgeS003G038082P07AtanSeries
    q11EdgeS003G038082P07AtanDown_exact q11EdgeS003G038082P07AtanUp_exact q11EdgeS003G038082P07AtanH0_exact q11EdgeS003G038082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P07AtanDown = N3.frac (-38908968945) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082P07AtanUp = N3.frac (-2431810559) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G038082P07AtanH0 = N3.frac (2581172791399264686973017490702040047120956752330923693489131814774075464126491188966146045861751330019574338777601872701) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_124873c0e45bed8f
  have hBridge7 : q11EdgeS003G038082P07AtanP6 = N3.frac (12039173415856584772609753302146249199213708670038691361616776705144072712532871426455023138284106155913660797296209746337890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_af4798f64b65e389
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-38908968945 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38908968944 rfl
  have hBridge11 : q11EdgeS003G038082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (((1 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt15 : (-38908968945 : Int) * (2581172791399264686973017490702040047120956752330923693489131814774075464126491188966146045861751330019574338777601872701 : Int) * (((1 * 2 ^ 440 : Nat) : Int) : Int) = (-100430771982232952801268283598667502441575642935131966353133328476055994424784107223299903154769428263044064189616620526497052270445 : Int) * 1099511627776 * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanH0) = N3.frac (-100430771982232952801268283598667502441575642935131966353133328476055994424784107223299903154769428263044064189616620526497052270445) (((1 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G038082P07AtanDown) = N3.frac (38908968945) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-38908968945) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (38908968945 : Int) * (12039173415856584772609753302146249199213708670038691361616776705144072712532871426455023138284106155913660797296209746337890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (468431824561033427491232777837319611940437309060812694137586929811450146922763406623616346726752727007527956063262164986467313804931640625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G038082P07AtanDown) * q11EdgeS003G038082P07AtanP6) = N3.frac (468431824561033427491232777837319611940437309060812694137586929811450146922763406623616346726752727007527956063262164986467313804931640625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (468431824561033427491232777837319611940437309060812694137586929811450146922763406623616346726752727007527956063262164986467313804931640625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (468431824561033427491232777837319611940437309060812694137586929811450146922763406623616346726752727007527956063262164986467313804931640625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G038082P07AtanDown) * q11EdgeS003G038082P07AtanP6) / (13 : Rat)) = N3.frac (468431824561033427491232777837319611940437309060812694137586929811450146922763406623616346726752727007527956063262164986467313804931640625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((1 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt33 : ((-100430771982232952801268283598667502441575642935131966353133328476055994424784107223299903154769428263044064189616620526497052270445 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (468431824561033427491232777837319611940437309060812694137586929811450146922763406623616346726752727007527956063262164986467313804931640625 : Int) * ((1 * 2 ^ 440 : Nat) : Int)) * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (-1578373593330961809832304459193145374277952534596253461234461114252033347524017547224394339183475230798046635694386990195783360598505524114776539310260628785 : Int) * ((1 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanH0) - (((-q11EdgeS003G038082P07AtanDown) * q11EdgeS003G038082P07AtanP6) / (13 : Rat))) = N3.frac (-1578373593330961809832304459193145374277952534596253461234461114252033347524017547224394339183475230798046635694386990195783360598505524114776539310260628785) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((1 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt38 : ((-100430771982232952801268283598667502441575642935131966353133328476055994424784107223299903154769428263044064189616620526497052270445 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (468431824561033427491232777837319611940437309060812694137586929811450146922763406623616346726752727007527956063262164986467313804931640625 : Int) * ((1 * 2 ^ 440 : Nat) : Int)) * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (-1578373593330961808895440810071078519295486978921614237353586496130407959248843687601494045337948417550813942240881536180727448471981194141841911700397347535 : Int) * ((1 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanH0) + (((-q11EdgeS003G038082P07AtanDown) * q11EdgeS003G038082P07AtanP6) / (13 : Rat))) = N3.frac (-1578373593330961808895440810071078519295486978921614237353586496130407959248843687601494045337948417550813942240881536180727448471981194141841911700397347535) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-2431810559 : Int) * 1099511627776 - (-38908968945 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G038082P07AtanUp - q11EdgeS003G038082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt48 : ((-1578373593330961808895440810071078519295486978921614237353586496130407959248843687601494045337948417550813942240881536180727448471981194141841911700397347535 : Int) * 1099511627776 + (1 : Int) * ((13 * 2 ^ 520 : Nat) : Int)) * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (-1578373593290379077741332911063117755308175816946882461498941871169238918773713854996837092276384438210988546615803786076149162374340370458011163991415575247 : Int) * ((13 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanH0) + (((-q11EdgeS003G038082P07AtanDown) * q11EdgeS003G038082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P07AtanUp - q11EdgeS003G038082P07AtanDown)) = N3.frac (-1578373593290379077741332911063117755308175816946882461498941871169238918773713854996837092276384438210988546615803786076149162374340370458011163991415575247) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G038082P07AtanSeries.lo = N3.frac (-1578373593330961809832304459193145374277952534596253461234461114252033347524017547224394339183475230798046635694386990195783360598505524114776539310260628785) (((13 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae86d0bc89ba972
  have hBridge53 : q11EdgeS003G038082P07AtanSeries.hi = N3.frac (-1578373593290379077741332911063117755308175816946882461498941871169238918773713854996837092276384438210988546615803786076149162374340370458011163991415575247) (((13 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc8bf6669a7a45eb
  have hInt54 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt55 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt56 : (-1578373593330961809832304459193145374277952534596253461234461114252033347524017547224394339183475230798046635694386990195783360598505524114776539310260628785 : Int) * ((13 * 2 ^ 520 : Nat) : Int) = (-1578373593330961809832304459193145374277952534596253461234461114252033347524017547224394339183475230798046635694386990195783360598505524114776539310260628785 : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanH0) - (((-q11EdgeS003G038082P07AtanDown) * q11EdgeS003G038082P07AtanP6) / (13 : Rat))) = q11EdgeS003G038082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt59 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt60 : (-1578373593290379077741332911063117755308175816946882461498941871169238918773713854996837092276384438210988546615803786076149162374340370458011163991415575247 : Int) * ((13 * 2 ^ 520 : Nat) : Int) = (-1578373593290379077741332911063117755308175816946882461498941871169238918773713854996837092276384438210988546615803786076149162374340370458011163991415575247 : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G038082P07AtanDown * q11EdgeS003G038082P07AtanH0) + (((-q11EdgeS003G038082P07AtanDown) * q11EdgeS003G038082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P07AtanUp - q11EdgeS003G038082P07AtanDown)) = q11EdgeS003G038082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_d1e943cecbf9b9f0 : q11EdgeS003G038082P07AtanShifted.lo = N3.frac (9112421057572028586448875753081012184211780600718207747662210348996878124569663344455530081321804293048293299681484204398443625112503688944720966135506044399297441878372891) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_876d1f7c9542103b : q11EdgeS003G038082P07AtanShifted.hi = N3.frac (1822484211518275988222506085991499657274366682357863509185130150828669249211205132185351095075927741403643523860598241896590372995390616942577946835885237097440448762322017) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanShifted_exact : atanS q11EdgeS003G038082P07AtanReduced = q11EdgeS003G038082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082P07AtanReduced q11EdgeS003G038082P07AtanRatio q11EdgeS003G038082P07AtanIndex q11EdgeS003G038082P07AtanSeries q11EdgeS003G038082P07AtanShifted
    q11EdgeS003G038082P07AtanIndex_exact q11EdgeS003G038082P07AtanRatio_exact q11EdgeS003G038082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G038082P07AtanSeries.lo = N3.frac (-1578373593330961809832304459193145374277952534596253461234461114252033347524017547224394339183475230798046635694386990195783360598505524114776539310260628785) (((13 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae86d0bc89ba972
  have hBridge9 : q11EdgeS003G038082P07AtanSeries.hi = N3.frac (-1578373593290379077741332911063117755308175816946882461498941871169238918773713854996837092276384438210988546615803786076149162374340370458011163991415575247) (((13 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc8bf6669a7a45eb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt12 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt13 : ((463647609000806116214 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (-1578373593330961809832304459193145374277952534596253461234461114252033347524017547224394339183475230798046635694386990195783360598505524114776539310260628785 : Int) * 1000000000000000000000) * (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) = (9112421057572028586448875753081012184211780600718207747662210348996878124569663344455530081321804293048293299681484204398443625112503688944720966135506044399297441878372891 : Int) * 1000000000000000000000 * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G038082P07AtanSeries.lo) = N3.frac (9112421057572028586448875753081012184211780600718207747662210348996878124569663344455530081321804293048293299681484204398443625112503688944720966135506044399297441878372891) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt17 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt18 : ((463647609000806116215 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (-1578373593290379077741332911063117755308175816946882461498941871169238918773713854996837092276384438210988546615803786076149162374340370458011163991415575247 : Int) * 1000000000000000000000) * (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) = (1822484211518275988222506085991499657274366682357863509185130150828669249211205132185351095075927741403643523860598241896590372995390616942577946835885237097440448762322017 : Int) * 1000000000000000000000 * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G038082P07AtanSeries.hi) = N3.frac (1822484211518275988222506085991499657274366682357863509185130150828669249211205132185351095075927741403643523860598241896590372995390616942577946835885237097440448762322017) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G038082P07AtanShifted.lo = N3.frac (9112421057572028586448875753081012184211780600718207747662210348996878124569663344455530081321804293048293299681484204398443625112503688944720966135506044399297441878372891) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1e943cecbf9b9f0
  have hBridge21 : q11EdgeS003G038082P07AtanShifted.hi = N3.frac (1822484211518275988222506085991499657274366682357863509185130150828669249211205132185351095075927741403643523860598241896590372995390616942577946835885237097440448762322017) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_876d1f7c9542103b
  have hInt22 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt23 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt24 : (9112421057572028586448875753081012184211780600718207747662210348996878124569663344455530081321804293048293299681484204398443625112503688944720966135506044399297441878372891 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) = (9112421057572028586448875753081012184211780600718207747662210348996878124569663344455530081321804293048293299681484204398443625112503688944720966135506044399297441878372891 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G038082P07AtanSeries.lo) = q11EdgeS003G038082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt27 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt28 : (1822484211518275988222506085991499657274366682357863509185130150828669249211205132185351095075927741403643523860598241896590372995390616942577946835885237097440448762322017 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) = (1822484211518275988222506085991499657274366682357863509185130150828669249211205132185351095075927741403643523860598241896590372995390616942577946835885237097440448762322017 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G038082P07AtanSeries.hi) = q11EdgeS003G038082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G038082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_be395f3fa67b2f20 : q11EdgeS003G038082P07AtanPositive.lo = N3.frac (4861894714444349388393069275585815914711039613149186002470795484574683464839213815176439943221298045461198272964178985927429602606263667446196590531680403348009744522568607) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6c11e12cb778401 : q11EdgeS003G038082P07AtanPositive.hi = N3.frac (24309473572241098296735386249562190286490679541963936783064458694516285051340638361816549458547476564309621962442993819829060070129913435306951281540063433102186701692734949) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P07AtanPositive_exact : atanP q11EdgeS003G038082P07AtanMagnitude = q11EdgeS003G038082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082P07AtanMagnitude q11EdgeS003G038082P07AtanReduced q11EdgeS003G038082P07AtanShifted q11EdgeS003G038082P07AtanPositive
    q11EdgeS003G038082P07AtanReduced_exact q11EdgeS003G038082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P07AtanMagnitude = N3.frac (754688945678444913707) (344541682356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (344541682356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344541682356249999999 rfl
  have hInt7 : (1 : Int) * 344541682356250000000 < (754688945678444913707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410147263322194913706 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082P07AtanShifted.lo = N3.frac (9112421057572028586448875753081012184211780600718207747662210348996878124569663344455530081321804293048293299681484204398443625112503688944720966135506044399297441878372891) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1e943cecbf9b9f0
  have hBridge24 : q11EdgeS003G038082P07AtanShifted.hi = N3.frac (1822484211518275988222506085991499657274366682357863509185130150828669249211205132185351095075927741403643523860598241896590372995390616942577946835885237097440448762322017) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_876d1f7c9542103b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt32 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt33 : ((157079632679489661923 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) - (1822484211518275988222506085991499657274366682357863509185130150828669249211205132185351095075927741403643523860598241896590372995390616942577946835885237097440448762322017 : Int) * 100000000000000000000) * (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) = (4861894714444349388393069275585815914711039613149186002470795484574683464839213815176439943221298045461198272964178985927429602606263667446196590531680403348009744522568607 : Int) * 100000000000000000000 * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P07AtanShifted.hi) = N3.frac (4861894714444349388393069275585815914711039613149186002470795484574683464839213815176439943221298045461198272964178985927429602606263667446196590531680403348009744522568607) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt42 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt43 : ((314159265358979323847 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) - (9112421057572028586448875753081012184211780600718207747662210348996878124569663344455530081321804293048293299681484204398443625112503688944720966135506044399297441878372891 : Int) * 200000000000000000000) * (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) = (24309473572241098296735386249562190286490679541963936783064458694516285051340638361816549458547476564309621962442993819829060070129913435306951281540063433102186701692734949 : Int) * 200000000000000000000 * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P07AtanShifted.lo) = N3.frac (24309473572241098296735386249562190286490679541963936783064458694516285051340638361816549458547476564309621962442993819829060070129913435306951281540063433102186701692734949) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082P07AtanPositive.lo = N3.frac (4861894714444349388393069275585815914711039613149186002470795484574683464839213815176439943221298045461198272964178985927429602606263667446196590531680403348009744522568607) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be395f3fa67b2f20
  have hBridge46 : q11EdgeS003G038082P07AtanPositive.hi = N3.frac (24309473572241098296735386249562190286490679541963936783064458694516285051340638361816549458547476564309621962442993819829060070129913435306951281540063433102186701692734949) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6c11e12cb778401
  have hInt47 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt48 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt49 : (4861894714444349388393069275585815914711039613149186002470795484574683464839213815176439943221298045461198272964178985927429602606263667446196590531680403348009744522568607 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) = (4861894714444349388393069275585815914711039613149186002470795484574683464839213815176439943221298045461198272964178985927429602606263667446196590531680403348009744522568607 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P07AtanShifted.hi) = q11EdgeS003G038082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt52 : (((6198883056640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt53 : (24309473572241098296735386249562190286490679541963936783064458694516285051340638361816549458547476564309621962442993819829060070129913435306951281540063433102186701692734949 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) = (24309473572241098296735386249562190286490679541963936783064458694516285051340638361816549458547476564309621962442993819829060070129913435306951281540063433102186701692734949 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P07AtanShifted.lo) = q11EdgeS003G038082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082P07AtanValue_exact : atanI q11EdgeS003G038082P07AtanArgument = q11EdgeS003G038082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082P07AtanArgument q11EdgeS003G038082P07AtanMagnitude q11EdgeS003G038082P07AtanPositive q11EdgeS003G038082P07AtanValue
    q11EdgeS003G038082P07AtanMagnitude_exact q11EdgeS003G038082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P07AtanArgument = N3.frac (754688945678444913707) (344541682356250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (344541682356250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 344541682356249999999 rfl
  have hInt7 : (0 : Int) * 344541682356250000000 ≤ (754688945678444913707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 754688945678444913707 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P07AtanPositive.lo = N3.frac (4861894714444349388393069275585815914711039613149186002470795484574683464839213815176439943221298045461198272964178985927429602606263667446196590531680403348009744522568607) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_be395f3fa67b2f20
  have hBridge10 : q11EdgeS003G038082P07AtanPositive.hi = N3.frac (24309473572241098296735386249562190286490679541963936783064458694516285051340638361816549458547476564309621962442993819829060070129913435306951281540063433102186701692734949) (((6198883056640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6c11e12cb778401
  have hInt11 : 0 < ((1239776611328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt12 : (1256215628448 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) ≤ (4861894714444349388393069275585815914711039613149186002470795484574683464839213815176439943221298045461198272964178985927429602606263667446196590531680403348009744522568607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3994901938193112751976213174302249582354893055504907827408976836848216486872346409693156310037431974065345796851149377199157989223387332526447755151452009919309051206828032 rfl
  have hInt13 : (4861894714444349388393069275585815914711039613149186002470795484574683464839213815176439943221298045461198272964178985927429602606263667446196590531680403348009744522568607 : Int) * 1099511627776 < ((1256215628448 : Int)+1) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 260505852071871679040933431573629315526741604351076398919301941676757448453730511655094809986243430230806892514678715112824444286263678442879330714736790080690948793171967 rfl
  have hBridge14 : (rdn q11EdgeS003G038082P07AtanPositive.lo) = N3.frac (1256215628448) 1099511627776 := root129_rdn_cert (1256215628448 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((6198883056640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 6198883056640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6198883056640624)
  have hInt16 : ((1256215628450 : Int)-1) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) < (24309473572241098296735386249562190286490679541963936783064458694516285051340638361816549458547476564309621962442993819829060070129913435306951281540063433102186701692734949 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19974510322518043020538980280246950605122348684315081013815414704999008813822213825099764967906363662119591201978913354752829786810984603883660926054325723239538368314343423 rfl
  have hInt17 : (24309473572241098296735386249562190286490679541963936783064458694516285051340638361816549458547476564309621962442993819829060070129913435306951281540063433102186701692734949 : Int) * 1099511627776 ≤ (1256215628450 : Int) * ((6198883056640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1302528628806879134546752749132443884285824614964840117825979187625860862808170781641490632212013359361172244850227106807082380737270450962974503276618276760461631685656576 rfl
  have hBridge18 : (rup q11EdgeS003G038082P07AtanPositive.hi) = N3.frac (1256215628450) 1099511627776 := root129_rup_cert (1256215628450 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082P07AtanValue.lo = N3.frac (39256738389) (34359738368) := rfl
  have hBridge20 : q11EdgeS003G038082P07AtanValue.hi = N3.frac (628107814225) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1256215628448 : Int) * 34359738368 = (39256738389 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082P07AtanPositive.lo) = q11EdgeS003G038082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1256215628450 : Int) * 549755813888 = (628107814225 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082P07AtanPositive.hi) = q11EdgeS003G038082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082P07 : EV := ⟨⟨((-157821020793 : Rat) / 549755813888), ((-78910510395 : Rat) / 274877906944)⟩, ⟨((498913396509 : Rat) / 2199023255552), ((124728349129 : Rat) / 549755813888)⟩, ⟨((39256738389 : Rat) / 34359738368), ((628107814225 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G038082P07AtU_exact : edge q11EdgeS003G038082P07U q11EdgeS003G038082Y = q11EdgeS003G038082P07 := by
  refine q11Edge082_exact q11EdgeS003G038082P07U q11EdgeS003G038082Y q11EdgeS003G038082P07LogArgument q11EdgeS003G038082P07AtanArgument q11EdgeS003G038082P07LogValue q11EdgeS003G038082P07AtanValue q11EdgeS003G038082P07
    q11EdgeS003G038082P07LogArgument_exact q11EdgeS003G038082P07AtanArgument_exact q11EdgeS003G038082P07LogValue_exact q11EdgeS003G038082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P07U = N3.frac (754688945678444913707) (661218674969851855625) := rfl
  have hBridge5 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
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
  have hInt17 : 0 < (661218674969851855625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661218674969851855624 rfl
  have hInt18 : (0 : Int) * 661218674969851855625 ≤ (754688945678444913707 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 754688945678444913707 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082P07LogValue.lo = N3.frac (498913396509) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G038082P07LogValue.hi = N3.frac (124728349129) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (498913396509 : Int) * (2199023255552 : Int) = (498913396509 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.lo) = N3.frac (498913396509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (124728349129 : Int) * (549755813888 : Int) = (124728349129 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.hi) = N3.frac (124728349129) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082P07AtanValue.lo = N3.frac (39256738389) (34359738368) := rfl
  have hBridge37 : q11EdgeS003G038082P07AtanValue.hi = N3.frac (628107814225) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((498913396509 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1700109859043 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1700109859043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (661218674969851855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1454035243263983363007635783680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (754688945678444913707 : Int) * (-1700109859043 : Int) * (1454035243263983363007635783680000 : Int) = (-1283054117058691266245848068602401 : Int) * 661218674969851855625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1283054117058691266245848068602401) (1454035243263983363007635783680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (283991258449996750587428864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (39256738389 : Int) * (283991258449996750587428864 : Int) = (169069783604565541863515625 : Int) * 1057949879951762969 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082P07AtanValue.lo) = N3.frac (169069783604565541863515625) (283991258449996750587428864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1454035243263983363007635783680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (283991258449996750587428864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1454035243263983363007635783680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1283054117058691266245848068602401 : Int) * 283991258449996750587428864 + (169069783604565541863515625 : Int) * 1454035243263983363007635783680000) * (1454035243263983363007635783680000 : Int) = (-417416825003315691904648068602401 : Int) * 1454035243263983363007635783680000 * 283991258449996750587428864 := rfl
  have hBridge57 : ((q11EdgeS003G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P07AtanValue.lo)) = N3.frac (-417416825003315691904648068602401) (1454035243263983363007635783680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((124728349129 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-425027464759 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.hi) - (1 : Rat)) = N3.frac (-425027464759) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (661218674969851855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (363508810815995840751908945920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (754688945678444913707 : Int) * (-425027464759 : Int) * (363508810815995840751908945920000 : Int) = (-320763529263352110906524738551613 : Int) * 661218674969851855625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.hi) - (1 : Rat))) = N3.frac (-320763529263352110906524738551613) (363508810815995840751908945920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (628107814225 : Int) * (4543860135199948009398861824 : Int) = (2705116537677355440845703125 : Int) * 1057949879951762969 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082P07AtanValue.hi) = N3.frac (2705116537677355440845703125) (4543860135199948009398861824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (363508810815995840751908945920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (363508810815995840751908945920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-320763529263352110906524738551613 : Int) * 4543860135199948009398861824 + (2705116537677355440845703125 : Int) * 363508810815995840751908945920000) * (363508810815995840751908945920000 : Int) = (-104354206249163675638868488551613 : Int) * 363508810815995840751908945920000 * 4543860135199948009398861824 := rfl
  have hBridge77 : ((q11EdgeS003G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P07AtanValue.hi)) = N3.frac (-104354206249163675638868488551613) (363508810815995840751908945920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1454035243263983363007635783680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-315642041586 : Int) * 1454035243263983363007635783680000 ≤ (-417416825003315691904648068602401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1354490039185004378423819264589824 rfl
  have hInt80 : (-417416825003315691904648068602401 : Int) * 1099511627776 < ((-315642041586 : Int)+1) * 1454035243263983363007635783680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99545204078978984583816519090175 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P07AtanValue.lo))) = N3.frac (-315642041586) 1099511627776 := root129_rdn_cert (-315642041586 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (363508810815995840751908945920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-315642041580 : Int)-1) * 363508810815995840751908945920000 < (-104354206249163675638868488551613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352037266193529231029690079117311 rfl
  have hInt84 : (-104354206249163675638868488551613 : Int) * 1099511627776 ≤ (-315642041580 : Int) * 363508810815995840751908945920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11471544622466609722218866802688 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P07AtanValue.hi))) = N3.frac (-315642041580) 1099511627776 := root129_rup_cert (-315642041580 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082P07.g.lo = N3.frac (-157821020793) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-315642041586 : Int) * 549755813888 = (-157821020793 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P07AtanValue.lo))) = q11EdgeS003G038082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082P07.g.hi = N3.frac (-78910510395) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-315642041580 : Int) * 274877906944 = (-78910510395 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P07AtanValue.hi))) = q11EdgeS003G038082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082P07.l.lo = N3.frac (498913396509) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (498913396509 : Int) * 2199023255552 = (498913396509 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.lo) = q11EdgeS003G038082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082P07.l.hi = N3.frac (124728349129) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (124728349129 : Int) * 549755813888 = (124728349129 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P07LogValue.hi) = q11EdgeS003G038082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082P07.a.lo = N3.frac (39256738389) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (39256738389 : Int) * 34359738368 = (39256738389 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS003G038082P07AtanValue.lo = q11EdgeS003G038082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082P07.a.hi = N3.frac (628107814225) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (628107814225 : Int) * 549755813888 = (628107814225 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G038082P07AtanValue.hi = q11EdgeS003G038082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082P07_exact : edge (q11EdgeS003G038082X - pinnedEdge 7) q11EdgeS003G038082Y = q11EdgeS003G038082P07 := by
  rw [q11EdgeS003G038082P07U_exact]
  exact q11EdgeS003G038082P07AtU_exact

end Li2Lean.P0.Q11Data
end
