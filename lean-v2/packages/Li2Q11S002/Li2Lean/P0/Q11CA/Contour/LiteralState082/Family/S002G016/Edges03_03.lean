/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G016.Coordinates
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
def q11EdgeS002G016082P03U : Rat := ((34709722171072416279 : Rat) / 19638637227718761250)
def q11EdgeS002G016082P03LogArgument : Rat := ((1215763824147722689198410643785464205841 : Rat) / 385676072161941232412666725234501562500)
def q11EdgeS002G016082P03AtanArgument : Rat := ((34709722171072416279 : Rat) / 3316475682812500000)
theorem q11EdgeS002G016082P03U_exact : q11EdgeS002G016082X - pinnedEdge 3 = q11EdgeS002G016082P03U := by
  have hBridge1 : q11EdgeS002G016082X = N3.frac (187935481753586568241) (78554548910875045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78554548910875045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19638637227718761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187935481753586568241 : Int) * 32 - (20 : Int) * 78554548910875045000) * (19638637227718761250 : Int) = (34709722171072416279 : Int) * 78554548910875045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G016082X - pinnedEdge 3) = N3.frac (34709722171072416279) (19638637227718761250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G016082P03U = N3.frac (34709722171072416279) (19638637227718761250) := rfl
  have hInt9 : (19638637227718761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19638637227718761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34709722171072416279 : Int) * 19638637227718761250 = (34709722171072416279 : Int) * 19638637227718761250 := rfl
  have hBridge12 : (q11EdgeS002G016082X - pinnedEdge 3) = q11EdgeS002G016082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G016082P03LogArgument_exact : q11EdgeS002G016082P03U ^ 2 + q11EdgeS002G016082Y ^ 2 = q11EdgeS002G016082P03LogArgument := by
  have hBridge1 : q11EdgeS002G016082P03U = N3.frac (34709722171072416279) (19638637227718761250) := rfl
  have hInt2 : (19638637227718761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19638637227718761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (385676072161941232412666725234501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34709722171072416279 : Int) * (34709722171072416279 : Int) * (385676072161941232412666725234501562500 : Int) = (1204764813193036051090500487535464205841 : Int) * 19638637227718761250 * 19638637227718761250 := rfl
  have hBridge6 : (q11EdgeS002G016082P03U * q11EdgeS002G016082P03U) = N3.frac (1204764813193036051090500487535464205841) (385676072161941232412666725234501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03U ^ 2) = (q11EdgeS002G016082P03U * q11EdgeS002G016082P03U) := pow_two q11EdgeS002G016082P03U
  have hBridge8 : (q11EdgeS002G016082P03U ^ 2) = N3.frac (1204764813193036051090500487535464205841) (385676072161941232412666725234501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt10 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2653180546250000 : Int) * (2653180546250000 : Int) * (246832686183642388744106704150081 : Int) = (7039367010999448389062500000000 : Int) * 15710909782175009 * 15710909782175009 := rfl
  have hBridge14 : (q11EdgeS002G016082Y * q11EdgeS002G016082Y) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G016082Y ^ 2) = (q11EdgeS002G016082Y * q11EdgeS002G016082Y) := pow_two q11EdgeS002G016082Y
  have hBridge16 : (q11EdgeS002G016082Y ^ 2) = N3.frac (7039367010999448389062500000000) (246832686183642388744106704150081) := hBridge15.trans hBridge14
  have hInt17 : (385676072161941232412666725234501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246832686183642388744106704150081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (385676072161941232412666725234501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1204764813193036051090500487535464205841 : Int) * 246832686183642388744106704150081 + (7039367010999448389062500000000 : Int) * 385676072161941232412666725234501562500) * (385676072161941232412666725234501562500 : Int) = (1215763824147722689198410643785464205841 : Int) * 385676072161941232412666725234501562500 * 246832686183642388744106704150081 := rfl
  have hBridge21 : ((q11EdgeS002G016082P03U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = N3.frac (1215763824147722689198410643785464205841) (385676072161941232412666725234501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G016082P03LogArgument = N3.frac (1215763824147722689198410643785464205841) (385676072161941232412666725234501562500) := rfl
  have hInt23 : (385676072161941232412666725234501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (385676072161941232412666725234501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1215763824147722689198410643785464205841 : Int) * 385676072161941232412666725234501562500 = (1215763824147722689198410643785464205841 : Int) * 385676072161941232412666725234501562500 := rfl
  have hBridge26 : ((q11EdgeS002G016082P03U ^ 2) + (q11EdgeS002G016082Y ^ 2)) = q11EdgeS002G016082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G016082P03AtanArgument_exact : q11EdgeS002G016082P03U / q11EdgeS002G016082Y = q11EdgeS002G016082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G016082P03U = N3.frac (34709722171072416279) (19638637227718761250) := rfl
  have hBridge2 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
  have hInt3 : (19638637227718761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3316475682812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2653180546250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34709722171072416279 : Int) * 15710909782175009 * (3316475682812500000 : Int) = (34709722171072416279 : Int) * 19638637227718761250 * (2653180546250000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G016082P03U / q11EdgeS002G016082Y) = N3.frac (34709722171072416279) (3316475682812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G016082P03AtanArgument = N3.frac (34709722171072416279) (3316475682812500000) := rfl
  have hInt10 : (3316475682812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3316475682812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34709722171072416279 : Int) * 3316475682812500000 = (34709722171072416279 : Int) * 3316475682812500000 := rfl
  have hBridge13 : (q11EdgeS002G016082P03U / q11EdgeS002G016082Y) = q11EdgeS002G016082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G016082P03LogK : Int := 2
def q11EdgeS002G016082P03LogDown : Rat := ((433247794511 : Rat) / 549755813888)
def q11EdgeS002G016082P03LogUp : Rat := ((866495589023 : Rat) / 1099511627776)
def q11EdgeS002G016082P03LogY : Rat := ((-116508019377 : Rat) / 983003608399)
theorem q11EdgeS002G016082P03LogK_exact : logRed q11EdgeS002G016082P03LogArgument = q11EdgeS002G016082P03LogK := by
  have hBridge1 : q11EdgeS002G016082P03LogArgument = N3.frac (1215763824147722689198410643785464205841) (385676072161941232412666725234501562500) := rfl
  have hInt2 : (385676072161941232412666725234501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9933436504267639145621742320232094239 : Int) * 1215763824147722689198410643785464205841 + (31313098278718544703003050779874167300 : Int) * 385676072161941232412666725234501562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G016082P03LogArgument.num = (1215763824147722689198410643785464205841 : Int) ∧ q11EdgeS002G016082P03LogArgument.den = (385676072161941232412666725234501562500 : Nat) := N3.canonical hInt2 (-9933436504267639145621742320232094239) (31313098278718544703003050779874167300) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1215763824147722689198410643785464205841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1215763824147722689198410643785464205841 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1215763824147722689198410643785464205841 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 385676072161941232412666725234501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (385676072161941232412666725234501562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 385676072161941232412666725234501562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (385676072161941232412666725234501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (771352144323882464825333450469003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1215763824147722689198410643785464205841 : Int) * 1 * (771352144323882464825333450469003125000 : Int) = (1215763824147722689198410643785464205841 : Int) * 385676072161941232412666725234501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G016082P03LogArgument / pow2z (1 : Int)) = N3.frac (1215763824147722689198410643785464205841) (771352144323882464825333450469003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (771352144323882464825333450469003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771352144323882464825333450469003124999 rfl
  have hInt41 : (4 : Int) * 771352144323882464825333450469003125000 < (1215763824147722689198410643785464205841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561882895147638208293898129480380117522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G016082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G016082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G016082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1215763824147722689198410643785464205841 : Int) - (Nat.log2 385676072161941232412666725234501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G016082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G016082P03LogDown_exact : rdn (q11EdgeS002G016082P03LogArgument / pow2z q11EdgeS002G016082P03LogK) = q11EdgeS002G016082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G016082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P03LogArgument = N3.frac (1215763824147722689198410643785464205841) (385676072161941232412666725234501562500) := rfl
  have hInt10 : (385676072161941232412666725234501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1215763824147722689198410643785464205841 : Int) * 1 * (1542704288647764929650666900938006250000 : Int) = (1215763824147722689198410643785464205841 : Int) * 385676072161941232412666725234501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P03LogArgument / pow2z q11EdgeS002G016082P03LogK) = N3.frac (1215763824147722689198410643785464205841) (1542704288647764929650666900938006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1542704288647764929650666900938006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (866495589022 : Int) * 1542704288647764929650666900938006250000 ≤ (1215763824147722689198410643785464205841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1226609282543610557242797591953649539616 rfl
  have hInt18 : (1215763824147722689198410643785464205841 : Int) * 1099511627776 < ((866495589022 : Int)+1) * 1542704288647764929650666900938006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316095006104154372407869308984356710383 rfl
  have hBridge19 : (rdn (q11EdgeS002G016082P03LogArgument / pow2z q11EdgeS002G016082P03LogK)) = N3.frac (866495589022) 1099511627776 := root129_rdn_cert (866495589022 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P03LogDown = N3.frac (433247794511) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866495589022 : Int) * 549755813888 = (433247794511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G016082P03LogArgument / pow2z q11EdgeS002G016082P03LogK)) = q11EdgeS002G016082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P03LogUp_exact : rup (q11EdgeS002G016082P03LogArgument / pow2z q11EdgeS002G016082P03LogK) = q11EdgeS002G016082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G016082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G016082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G016082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P03LogArgument = N3.frac (1215763824147722689198410643785464205841) (385676072161941232412666725234501562500) := rfl
  have hInt10 : (385676072161941232412666725234501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1542704288647764929650666900938006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1215763824147722689198410643785464205841 : Int) * 1 * (1542704288647764929650666900938006250000 : Int) = (1215763824147722689198410643785464205841 : Int) * 385676072161941232412666725234501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P03LogArgument / pow2z q11EdgeS002G016082P03LogK) = N3.frac (1215763824147722689198410643785464205841) (1542704288647764929650666900938006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1542704288647764929650666900938006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((866495589023 : Int)-1) * 1542704288647764929650666900938006250000 < (1215763824147722689198410643785464205841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1226609282543610557242797591953649539615 rfl
  have hInt18 : (1215763824147722689198410643785464205841 : Int) * 1099511627776 ≤ (866495589023 : Int) * 1542704288647764929650666900938006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316095006104154372407869308984356710384 rfl
  have hBridge19 : (rup (q11EdgeS002G016082P03LogArgument / pow2z q11EdgeS002G016082P03LogK)) = N3.frac (866495589023) 1099511627776 := root129_rup_cert (866495589023 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G016082P03LogUp = N3.frac (866495589023) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (866495589023 : Int) * 1099511627776 = (866495589023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G016082P03LogArgument / pow2z q11EdgeS002G016082P03LogK)) = q11EdgeS002G016082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G016082P03LogY_exact : logCoordinate q11EdgeS002G016082P03LogDown = q11EdgeS002G016082P03LogY := by
  have hBridge1 : q11EdgeS002G016082P03LogDown = N3.frac (433247794511) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((433247794511 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-116508019377 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G016082P03LogDown - (1 : Rat)) = N3.frac (-116508019377) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((433247794511 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (983003608399 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G016082P03LogDown + (1 : Rat)) = N3.frac (983003608399) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-116508019377 : Int) * 549755813888 * (983003608399 : Int) = (-116508019377 : Int) * 549755813888 * (983003608399 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G016082P03LogDown - (1 : Rat)) / (q11EdgeS002G016082P03LogDown + (1 : Rat))) = N3.frac (-116508019377) (983003608399) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G016082P03LogDown = ((q11EdgeS002G016082P03LogDown - (1 : Rat)) / (q11EdgeS002G016082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G016082P03LogDown = N3.frac (-116508019377) (983003608399) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt23 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-116508019377 : Int) * 983003608399 = (-116508019377 : Int) * 983003608399 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G016082P03LogDown = q11EdgeS002G016082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G016082P03LogH0 : Rat := ((325880168089779972158066129571365441697313691147968919001186327415735590913553577244079026802910803509417946954102535794572 : Rat) / 324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385)
def q11EdgeS002G016082P03LogH1 : Rat := ((338519413566784945931019900690674445833133944994461817201207172317505568624482407722965181346328609 : Rat) / 1006984719822233674201459030840222879358935610682083685842302752343269641518498136206288277048785155)
def q11EdgeS002G016082P03LogH2 : Rat := ((70178658404051204007992112473619466718119872018658624002462099005493088352 : Rat) / 347369274609216041892567309781911614261351233792750843673287026160348596385)
def q11EdgeS002G016082P03LogH3 : Rat := ((10384519305592463111186854718683767089901608431735 : Rat) / 71897066897202416595103570342861410572339615332877)
def q11EdgeS002G016082P03LogH4 : Rat := ((10751424102592362643988372 : Rat) / 95663313318419999790976899)
def q11EdgeS002G016082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P03LogP1 : Rat := ((13574118579151407468129 : Rat) / 966296094125454543343201)
def q11EdgeS002G016082P03LogP2 : Rat := ((184256695200863425093281342758787234150760641 : Rat) / 933728141522109306429916497959239098342072926401)
def q11EdgeS002G016082P03LogP3 : Rat := ((2501122229659078195106464679104213684349644707069422491133315110689 : Rat) / 902257856127833875045629376056913283795717490370781412138407860156749601)
def q11EdgeS002G016082P03LogP4 : Rat := ((33950529726343886748482289383996880944579889195962834976771282536681699583642758874730881 : Rat) / 871848242270332185455808684710149679098645550374098429300695023673826529453245139572543962812801)
def q11EdgeS002G016082P03LogP5 : Rat := ((460848516330396702603149423504331344576901406078932377040434194087043291743616826443429528991185546768459591649 : Rat) / 842463551175965005987028537026665158684736547871096860462297001880133564256048655127147908496218762847819604586259116001)
def q11EdgeS002G016082P03LogP6 : Rat := ((6255612407694798690294339728286596429067625042054742436299662068918922041219902275929290175445392538458211161407715131336020322054721 : Rat) / 814069238944394972062024425632638211743344140859789525574706974688624272047580921748283535741146706551451631793236032531603577685098157413659201)
theorem q11EdgeS002G016082P03LogH6_exact : hsum (q11EdgeS002G016082P03LogY ^ 2) 6 0 = q11EdgeS002G016082P03LogH6 := by
  have hBridge1 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt2 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge6 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge8 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G016082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G016082P03LogH5_exact : hsum (q11EdgeS002G016082P03LogY ^ 2) 5 1 = q11EdgeS002G016082P03LogH5 := by
  have hBridge1 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt2 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge6 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge8 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13574118579151407468129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 966296094125454543343201 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH6)) = q11EdgeS002G016082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P03LogY ^ 2) 5 0 q11EdgeS002G016082P03LogH6 q11EdgeS002G016082P03LogH5 q11EdgeS002G016082P03LogH6_exact hBridge32
theorem q11EdgeS002G016082P03LogH4_exact : hsum (q11EdgeS002G016082P03LogY ^ 2) 4 2 = q11EdgeS002G016082P03LogH4 := by
  have hBridge1 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt2 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge6 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge8 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P03LogH4 = N3.frac (10751424102592362643988372) (95663313318419999790976899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10629257035379999976775211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13574118579151407468129 : Int) * (1 : Int) * (10629257035379999976775211 : Int) = (13574118579151407468129 : Int) * 966296094125454543343201 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH5) = N3.frac (13574118579151407468129) (10629257035379999976775211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10629257035379999976775211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95663313318419999790976899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10629257035379999976775211 + (13574118579151407468129 : Int) * 9) * (95663313318419999790976899 : Int) = (10751424102592362643988372 : Int) * 9 * 10629257035379999976775211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH5)) = N3.frac (10751424102592362643988372) (95663313318419999790976899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95663313318419999790976899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95663313318419999790976899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10751424102592362643988372 : Int) * 95663313318419999790976899 = (10751424102592362643988372 : Int) * 95663313318419999790976899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH5)) = q11EdgeS002G016082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P03LogY ^ 2) 4 1 q11EdgeS002G016082P03LogH5 q11EdgeS002G016082P03LogH4 q11EdgeS002G016082P03LogH5_exact hBridge32
theorem q11EdgeS002G016082P03LogH3_exact : hsum (q11EdgeS002G016082P03LogY ^ 2) 3 3 = q11EdgeS002G016082P03LogH3 := by
  have hBridge1 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt2 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge6 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge8 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P03LogH3 = N3.frac (10384519305592463111186854718683767089901608431735) (71897066897202416595103570342861410572339615332877) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P03LogH4 = N3.frac (10751424102592362643988372) (95663313318419999790976899) := rfl
  have hInt19 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95663313318419999790976899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10271009556743202370729081477551630081762802190411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13574118579151407468129 : Int) * (10751424102592362643988372 : Int) * (10271009556743202370729081477551630081762802190411 : Int) = (16215678407037248636824748733162429734115177332 : Int) * 966296094125454543343201 * 95663313318419999790976899 := rfl
  have hBridge23 : ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH4) = N3.frac (16215678407037248636824748733162429734115177332) (10271009556743202370729081477551630081762802190411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10271009556743202370729081477551630081762802190411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71897066897202416595103570342861410572339615332877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10271009556743202370729081477551630081762802190411 + (16215678407037248636824748733162429734115177332 : Int) * 7) * (71897066897202416595103570342861410572339615332877 : Int) = (10384519305592463111186854718683767089901608431735 : Int) * 7 * 10271009556743202370729081477551630081762802190411 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH4)) = N3.frac (10384519305592463111186854718683767089901608431735) (71897066897202416595103570342861410572339615332877) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71897066897202416595103570342861410572339615332877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71897066897202416595103570342861410572339615332877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10384519305592463111186854718683767089901608431735 : Int) * 71897066897202416595103570342861410572339615332877 = (10384519305592463111186854718683767089901608431735 : Int) * 71897066897202416595103570342861410572339615332877 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH4)) = q11EdgeS002G016082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P03LogY ^ 2) 3 2 q11EdgeS002G016082P03LogH4 q11EdgeS002G016082P03LogH3 q11EdgeS002G016082P03LogH4_exact hBridge32
theorem q11EdgeS002G016082P03LogH2_exact : hsum (q11EdgeS002G016082P03LogY ^ 2) 2 4 = q11EdgeS002G016082P03LogH2 := by
  have hBridge1 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt2 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge6 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge8 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P03LogH2 = N3.frac (70178658404051204007992112473619466718119872018658624002462099005493088352) (347369274609216041892567309781911614261351233792750843673287026160348596385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P03LogH3 = N3.frac (10384519305592463111186854718683767089901608431735) (71897066897202416595103570342861410572339615332877) := rfl
  have hInt19 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71897066897202416595103570342861410572339615332877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69473854921843208378513461956382322852270246758550168734657405232069719277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13574118579151407468129 : Int) * (10384519305592463111186854718683767089901608431735 : Int) * (69473854921843208378513461956382322852270246758550168734657405232069719277 : Int) = (140960696441599125895730103447428773169925052021691053560938754684673815 : Int) * 966296094125454543343201 * 71897066897202416595103570342861410572339615332877 := rfl
  have hBridge23 : ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH3) = N3.frac (140960696441599125895730103447428773169925052021691053560938754684673815) (69473854921843208378513461956382322852270246758550168734657405232069719277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69473854921843208378513461956382322852270246758550168734657405232069719277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (347369274609216041892567309781911614261351233792750843673287026160348596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69473854921843208378513461956382322852270246758550168734657405232069719277 + (140960696441599125895730103447428773169925052021691053560938754684673815 : Int) * 5) * (347369274609216041892567309781911614261351233792750843673287026160348596385 : Int) = (70178658404051204007992112473619466718119872018658624002462099005493088352 : Int) * 5 * 69473854921843208378513461956382322852270246758550168734657405232069719277 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH3)) = N3.frac (70178658404051204007992112473619466718119872018658624002462099005493088352) (347369274609216041892567309781911614261351233792750843673287026160348596385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (347369274609216041892567309781911614261351233792750843673287026160348596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347369274609216041892567309781911614261351233792750843673287026160348596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70178658404051204007992112473619466718119872018658624002462099005493088352 : Int) * 347369274609216041892567309781911614261351233792750843673287026160348596385 = (70178658404051204007992112473619466718119872018658624002462099005493088352 : Int) * 347369274609216041892567309781911614261351233792750843673287026160348596385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH3)) = q11EdgeS002G016082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P03LogY ^ 2) 2 3 q11EdgeS002G016082P03LogH3 q11EdgeS002G016082P03LogH2 q11EdgeS002G016082P03LogH3_exact hBridge32
theorem q11EdgeS002G016082P03LogH1_exact : hsum (q11EdgeS002G016082P03LogY ^ 2) 1 5 = q11EdgeS002G016082P03LogH1 := by
  have hBridge1 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt2 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge6 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge8 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P03LogH1 = N3.frac (338519413566784945931019900690674445833133944994461817201207172317505568624482407722965181346328609) (1006984719822233674201459030840222879358935610682083685842302752343269641518498136206288277048785155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P03LogH2 = N3.frac (70178658404051204007992112473619466718119872018658624002462099005493088352) (347369274609216041892567309781911614261351233792750843673287026160348596385) := rfl
  have hInt19 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (347369274609216041892567309781911614261351233792750843673287026160348596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (335661573274077891400486343613407626452978536894027895280767584114423213839499378735429425682928385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13574118579151407468129 : Int) * (70178658404051204007992112473619466718119872018658624002462099005493088352 : Int) * (335661573274077891400486343613407626452978536894027895280767584114423213839499378735429425682928385 : Int) = (952613430902351510177852359088939793385136033477973973479862734360784928327676329178585221133408 : Int) * 966296094125454543343201 * 347369274609216041892567309781911614261351233792750843673287026160348596385 := rfl
  have hBridge23 : ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH2) = N3.frac (952613430902351510177852359088939793385136033477973973479862734360784928327676329178585221133408) (335661573274077891400486343613407626452978536894027895280767584114423213839499378735429425682928385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (335661573274077891400486343613407626452978536894027895280767584114423213839499378735429425682928385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1006984719822233674201459030840222879358935610682083685842302752343269641518498136206288277048785155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 335661573274077891400486343613407626452978536894027895280767584114423213839499378735429425682928385 + (952613430902351510177852359088939793385136033477973973479862734360784928327676329178585221133408 : Int) * 3) * (1006984719822233674201459030840222879358935610682083685842302752343269641518498136206288277048785155 : Int) = (338519413566784945931019900690674445833133944994461817201207172317505568624482407722965181346328609 : Int) * 3 * 335661573274077891400486343613407626452978536894027895280767584114423213839499378735429425682928385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH2)) = N3.frac (338519413566784945931019900690674445833133944994461817201207172317505568624482407722965181346328609) (1006984719822233674201459030840222879358935610682083685842302752343269641518498136206288277048785155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1006984719822233674201459030840222879358935610682083685842302752343269641518498136206288277048785155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1006984719822233674201459030840222879358935610682083685842302752343269641518498136206288277048785155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (338519413566784945931019900690674445833133944994461817201207172317505568624482407722965181346328609 : Int) * 1006984719822233674201459030840222879358935610682083685842302752343269641518498136206288277048785155 = (338519413566784945931019900690674445833133944994461817201207172317505568624482407722965181346328609 : Int) * 1006984719822233674201459030840222879358935610682083685842302752343269641518498136206288277048785155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH2)) = q11EdgeS002G016082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P03LogY ^ 2) 1 4 q11EdgeS002G016082P03LogH2 q11EdgeS002G016082P03LogH1 q11EdgeS002G016082P03LogH2_exact hBridge32
theorem q11EdgeS002G016082P03LogH0_exact : hsum (q11EdgeS002G016082P03LogY ^ 2) 0 6 = q11EdgeS002G016082P03LogH0 := by
  have hBridge1 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt2 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge6 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge8 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G016082P03LogH0 = N3.frac (325880168089779972158066129571365441697313691147968919001186327415735590913553577244079026802910803509417946954102535794572) (324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G016082P03LogH1 = N3.frac (338519413566784945931019900690674445833133944994461817201207172317505568624482407722965181346328609) (1006984719822233674201459030840222879358935610682083685842302752343269641518498136206288277048785155) := rfl
  have hInt19 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1006984719822233674201459030840222879358935610682083685842302752343269641518498136206288277048785155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13574118579151407468129 : Int) * (338519413566784945931019900690674445833133944994461817201207172317505568624482407722965181346328609 : Int) * (324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385 : Int) = (1531700887033444853060142816099355603690120217596627723201981691884168674974845020127082031866579813007399188392776134187 : Int) * 966296094125454543343201 * 1006984719822233674201459030840222879358935610682083685842302752343269641518498136206288277048785155 := rfl
  have hBridge23 : ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH1) = N3.frac (1531700887033444853060142816099355603690120217596627723201981691884168674974845020127082031866579813007399188392776134187) (324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385 + (1531700887033444853060142816099355603690120217596627723201981691884168674974845020127082031866579813007399188392776134187 : Int) * 1) * (324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385 : Int) = (325880168089779972158066129571365441697313691147968919001186327415735590913553577244079026802910803509417946954102535794572 : Int) * 1 * 324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH1)) = N3.frac (325880168089779972158066129571365441697313691147968919001186327415735590913553577244079026802910803509417946954102535794572) (324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (325880168089779972158066129571365441697313691147968919001186327415735590913553577244079026802910803509417946954102535794572 : Int) * 324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385 = (325880168089779972158066129571365441697313691147968919001186327415735590913553577244079026802910803509417946954102535794572 : Int) * 324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G016082P03LogY ^ 2) * q11EdgeS002G016082P03LogH1)) = q11EdgeS002G016082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G016082P03LogY ^ 2) 0 5 q11EdgeS002G016082P03LogH1 q11EdgeS002G016082P03LogH0 q11EdgeS002G016082P03LogH1_exact hBridge32
theorem q11EdgeS002G016082P03LogP0_exact : (q11EdgeS002G016082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P03LogP0 := by
  have hBridge1 : q11EdgeS002G016082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G016082P03LogP1_exact : (q11EdgeS002G016082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P03LogP1 := by
  have hBridge1 : q11EdgeS002G016082P03LogP1 = N3.frac (13574118579151407468129) (966296094125454543343201) := rfl
  have hBridge2 : q11EdgeS002G016082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt4 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge8 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge10 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13574118579151407468129 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 1 * 966296094125454543343201 := rfl
  have hBridge15 : (q11EdgeS002G016082P03LogP0 * (q11EdgeS002G016082P03LogY ^ 2)) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13574118579151407468129 : Int) * 966296094125454543343201 = (13574118579151407468129 : Int) * 966296094125454543343201 := rfl
  have hBridge19 : (q11EdgeS002G016082P03LogP0 * (q11EdgeS002G016082P03LogY ^ 2)) = q11EdgeS002G016082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P03LogY ^ 2) 0 q11EdgeS002G016082P03LogP0 q11EdgeS002G016082P03LogP1 q11EdgeS002G016082P03LogP0_exact hBridge19
theorem q11EdgeS002G016082P03LogP2_exact : (q11EdgeS002G016082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P03LogP2 := by
  have hBridge1 : q11EdgeS002G016082P03LogP2 = N3.frac (184256695200863425093281342758787234150760641) (933728141522109306429916497959239098342072926401) := rfl
  have hBridge2 : q11EdgeS002G016082P03LogP1 = N3.frac (13574118579151407468129) (966296094125454543343201) := rfl
  have hBridge3 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt4 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge8 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge10 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge9.trans hBridge8
  have hInt11 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (933728141522109306429916497959239098342072926401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13574118579151407468129 : Int) * (13574118579151407468129 : Int) * (933728141522109306429916497959239098342072926401 : Int) = (184256695200863425093281342758787234150760641 : Int) * 966296094125454543343201 * 966296094125454543343201 := rfl
  have hBridge15 : (q11EdgeS002G016082P03LogP1 * (q11EdgeS002G016082P03LogY ^ 2)) = N3.frac (184256695200863425093281342758787234150760641) (933728141522109306429916497959239098342072926401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (933728141522109306429916497959239098342072926401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (933728141522109306429916497959239098342072926401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184256695200863425093281342758787234150760641 : Int) * 933728141522109306429916497959239098342072926401 = (184256695200863425093281342758787234150760641 : Int) * 933728141522109306429916497959239098342072926401 := rfl
  have hBridge19 : (q11EdgeS002G016082P03LogP1 * (q11EdgeS002G016082P03LogY ^ 2)) = q11EdgeS002G016082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P03LogY ^ 2) 1 q11EdgeS002G016082P03LogP1 q11EdgeS002G016082P03LogP2 q11EdgeS002G016082P03LogP1_exact hBridge19
theorem q11EdgeS002G016082P03LogP3_exact : (q11EdgeS002G016082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P03LogP3 := by
  have hBridge1 : q11EdgeS002G016082P03LogP3 = N3.frac (2501122229659078195106464679104213684349644707069422491133315110689) (902257856127833875045629376056913283795717490370781412138407860156749601) := rfl
  have hBridge2 : q11EdgeS002G016082P03LogP2 = N3.frac (184256695200863425093281342758787234150760641) (933728141522109306429916497959239098342072926401) := rfl
  have hBridge3 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt4 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge8 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge10 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge9.trans hBridge8
  have hInt11 : (933728141522109306429916497959239098342072926401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (902257856127833875045629376056913283795717490370781412138407860156749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (184256695200863425093281342758787234150760641 : Int) * (13574118579151407468129 : Int) * (902257856127833875045629376056913283795717490370781412138407860156749601 : Int) = (2501122229659078195106464679104213684349644707069422491133315110689 : Int) * 933728141522109306429916497959239098342072926401 * 966296094125454543343201 := rfl
  have hBridge15 : (q11EdgeS002G016082P03LogP2 * (q11EdgeS002G016082P03LogY ^ 2)) = N3.frac (2501122229659078195106464679104213684349644707069422491133315110689) (902257856127833875045629376056913283795717490370781412138407860156749601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (902257856127833875045629376056913283795717490370781412138407860156749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (902257856127833875045629376056913283795717490370781412138407860156749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2501122229659078195106464679104213684349644707069422491133315110689 : Int) * 902257856127833875045629376056913283795717490370781412138407860156749601 = (2501122229659078195106464679104213684349644707069422491133315110689 : Int) * 902257856127833875045629376056913283795717490370781412138407860156749601 := rfl
  have hBridge19 : (q11EdgeS002G016082P03LogP2 * (q11EdgeS002G016082P03LogY ^ 2)) = q11EdgeS002G016082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P03LogY ^ 2) 2 q11EdgeS002G016082P03LogP2 q11EdgeS002G016082P03LogP3 q11EdgeS002G016082P03LogP2_exact hBridge19
theorem q11EdgeS002G016082P03LogP4_exact : (q11EdgeS002G016082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P03LogP4 := by
  have hBridge1 : q11EdgeS002G016082P03LogP4 = N3.frac (33950529726343886748482289383996880944579889195962834976771282536681699583642758874730881) (871848242270332185455808684710149679098645550374098429300695023673826529453245139572543962812801) := rfl
  have hBridge2 : q11EdgeS002G016082P03LogP3 = N3.frac (2501122229659078195106464679104213684349644707069422491133315110689) (902257856127833875045629376056913283795717490370781412138407860156749601) := rfl
  have hBridge3 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt4 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge8 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge10 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge9.trans hBridge8
  have hInt11 : (902257856127833875045629376056913283795717490370781412138407860156749601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (871848242270332185455808684710149679098645550374098429300695023673826529453245139572543962812801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2501122229659078195106464679104213684349644707069422491133315110689 : Int) * (13574118579151407468129 : Int) * (871848242270332185455808684710149679098645550374098429300695023673826529453245139572543962812801 : Int) = (33950529726343886748482289383996880944579889195962834976771282536681699583642758874730881 : Int) * 902257856127833875045629376056913283795717490370781412138407860156749601 * 966296094125454543343201 := rfl
  have hBridge15 : (q11EdgeS002G016082P03LogP3 * (q11EdgeS002G016082P03LogY ^ 2)) = N3.frac (33950529726343886748482289383996880944579889195962834976771282536681699583642758874730881) (871848242270332185455808684710149679098645550374098429300695023673826529453245139572543962812801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (871848242270332185455808684710149679098645550374098429300695023673826529453245139572543962812801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (871848242270332185455808684710149679098645550374098429300695023673826529453245139572543962812801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33950529726343886748482289383996880944579889195962834976771282536681699583642758874730881 : Int) * 871848242270332185455808684710149679098645550374098429300695023673826529453245139572543962812801 = (33950529726343886748482289383996880944579889195962834976771282536681699583642758874730881 : Int) * 871848242270332185455808684710149679098645550374098429300695023673826529453245139572543962812801 := rfl
  have hBridge19 : (q11EdgeS002G016082P03LogP3 * (q11EdgeS002G016082P03LogY ^ 2)) = q11EdgeS002G016082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P03LogY ^ 2) 3 q11EdgeS002G016082P03LogP3 q11EdgeS002G016082P03LogP4 q11EdgeS002G016082P03LogP3_exact hBridge19
theorem q11EdgeS002G016082P03LogP5_exact : (q11EdgeS002G016082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P03LogP5 := by
  have hBridge1 : q11EdgeS002G016082P03LogP5 = N3.frac (460848516330396702603149423504331344576901406078932377040434194087043291743616826443429528991185546768459591649) (842463551175965005987028537026665158684736547871096860462297001880133564256048655127147908496218762847819604586259116001) := rfl
  have hBridge2 : q11EdgeS002G016082P03LogP4 = N3.frac (33950529726343886748482289383996880944579889195962834976771282536681699583642758874730881) (871848242270332185455808684710149679098645550374098429300695023673826529453245139572543962812801) := rfl
  have hBridge3 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt4 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge8 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge10 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge9.trans hBridge8
  have hInt11 : (871848242270332185455808684710149679098645550374098429300695023673826529453245139572543962812801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (842463551175965005987028537026665158684736547871096860462297001880133564256048655127147908496218762847819604586259116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33950529726343886748482289383996880944579889195962834976771282536681699583642758874730881 : Int) * (13574118579151407468129 : Int) * (842463551175965005987028537026665158684736547871096860462297001880133564256048655127147908496218762847819604586259116001 : Int) = (460848516330396702603149423504331344576901406078932377040434194087043291743616826443429528991185546768459591649 : Int) * 871848242270332185455808684710149679098645550374098429300695023673826529453245139572543962812801 * 966296094125454543343201 := rfl
  have hBridge15 : (q11EdgeS002G016082P03LogP4 * (q11EdgeS002G016082P03LogY ^ 2)) = N3.frac (460848516330396702603149423504331344576901406078932377040434194087043291743616826443429528991185546768459591649) (842463551175965005987028537026665158684736547871096860462297001880133564256048655127147908496218762847819604586259116001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (842463551175965005987028537026665158684736547871096860462297001880133564256048655127147908496218762847819604586259116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (842463551175965005987028537026665158684736547871096860462297001880133564256048655127147908496218762847819604586259116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (460848516330396702603149423504331344576901406078932377040434194087043291743616826443429528991185546768459591649 : Int) * 842463551175965005987028537026665158684736547871096860462297001880133564256048655127147908496218762847819604586259116001 = (460848516330396702603149423504331344576901406078932377040434194087043291743616826443429528991185546768459591649 : Int) * 842463551175965005987028537026665158684736547871096860462297001880133564256048655127147908496218762847819604586259116001 := rfl
  have hBridge19 : (q11EdgeS002G016082P03LogP4 * (q11EdgeS002G016082P03LogY ^ 2)) = q11EdgeS002G016082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P03LogY ^ 2) 4 q11EdgeS002G016082P03LogP4 q11EdgeS002G016082P03LogP5 q11EdgeS002G016082P03LogP4_exact hBridge19
theorem q11EdgeS002G016082P03LogP6_exact : (q11EdgeS002G016082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P03LogP6 := by
  have hBridge1 : q11EdgeS002G016082P03LogP6 = N3.frac (6255612407694798690294339728286596429067625042054742436299662068918922041219902275929290175445392538458211161407715131336020322054721) (814069238944394972062024425632638211743344140859789525574706974688624272047580921748283535741146706551451631793236032531603577685098157413659201) := rfl
  have hBridge2 : q11EdgeS002G016082P03LogP5 = N3.frac (460848516330396702603149423504331344576901406078932377040434194087043291743616826443429528991185546768459591649) (842463551175965005987028537026665158684736547871096860462297001880133564256048655127147908496218762847819604586259116001) := rfl
  have hBridge3 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hInt4 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge8 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge10 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge9.trans hBridge8
  have hInt11 : (842463551175965005987028537026665158684736547871096860462297001880133564256048655127147908496218762847819604586259116001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (814069238944394972062024425632638211743344140859789525574706974688624272047580921748283535741146706551451631793236032531603577685098157413659201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (460848516330396702603149423504331344576901406078932377040434194087043291743616826443429528991185546768459591649 : Int) * (13574118579151407468129 : Int) * (814069238944394972062024425632638211743344140859789525574706974688624272047580921748283535741146706551451631793236032531603577685098157413659201 : Int) = (6255612407694798690294339728286596429067625042054742436299662068918922041219902275929290175445392538458211161407715131336020322054721 : Int) * 842463551175965005987028537026665158684736547871096860462297001880133564256048655127147908496218762847819604586259116001 * 966296094125454543343201 := rfl
  have hBridge15 : (q11EdgeS002G016082P03LogP5 * (q11EdgeS002G016082P03LogY ^ 2)) = N3.frac (6255612407694798690294339728286596429067625042054742436299662068918922041219902275929290175445392538458211161407715131336020322054721) (814069238944394972062024425632638211743344140859789525574706974688624272047580921748283535741146706551451631793236032531603577685098157413659201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (814069238944394972062024425632638211743344140859789525574706974688624272047580921748283535741146706551451631793236032531603577685098157413659201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (814069238944394972062024425632638211743344140859789525574706974688624272047580921748283535741146706551451631793236032531603577685098157413659201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6255612407694798690294339728286596429067625042054742436299662068918922041219902275929290175445392538458211161407715131336020322054721 : Int) * 814069238944394972062024425632638211743344140859789525574706974688624272047580921748283535741146706551451631793236032531603577685098157413659201 = (6255612407694798690294339728286596429067625042054742436299662068918922041219902275929290175445392538458211161407715131336020322054721 : Int) * 814069238944394972062024425632638211743344140859789525574706974688624272047580921748283535741146706551451631793236032531603577685098157413659201 := rfl
  have hBridge19 : (q11EdgeS002G016082P03LogP5 * (q11EdgeS002G016082P03LogY ^ 2)) = q11EdgeS002G016082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P03LogY ^ 2) 5 q11EdgeS002G016082P03LogP5 q11EdgeS002G016082P03LogP6 q11EdgeS002G016082P03LogP5_exact hBridge19
def q11EdgeS002G016082P03LogPositive : QI := ⟨((1262382278865 : Rat) / 1099511627776), ((157797784859 : Rat) / 137438953472)⟩
theorem q11EdgeS002G016082P03LogPositive_exact : logPos q11EdgeS002G016082P03LogArgument q11EdgeS002G016082P03LogK = q11EdgeS002G016082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G016082P03LogArgument q11EdgeS002G016082P03LogK q11EdgeS002G016082P03LogDown q11EdgeS002G016082P03LogUp q11EdgeS002G016082P03LogY q11EdgeS002G016082P03LogH0 q11EdgeS002G016082P03LogP6 q11EdgeS002G016082P03LogPositive
    q11EdgeS002G016082P03LogDown_exact q11EdgeS002G016082P03LogUp_exact q11EdgeS002G016082P03LogY_exact q11EdgeS002G016082P03LogH0_exact q11EdgeS002G016082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P03LogDown = N3.frac (433247794511) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G016082P03LogUp = N3.frac (866495589023) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082P03LogY = N3.frac (-116508019377) (983003608399) := rfl
  have hBridge7 : q11EdgeS002G016082P03LogH0 = N3.frac (325880168089779972158066129571365441697313691147968919001186327415735590913553577244079026802910803509417946954102535794572) (324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385) := rfl
  have hBridge8 : q11EdgeS002G016082P03LogP6 = N3.frac (6255612407694798690294339728286596429067625042054742436299662068918922041219902275929290175445392538458211161407715131336020322054721) (814069238944394972062024425632638211743344140859789525574706974688624272047580921748283535741146706551451631793236032531603577685098157413659201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (433247794511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 433247794510 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G016082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (983003608399 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 983003608398 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-116508019377 : Int) * 1 < (0 : Int) * 983003608399 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116508019376 rfl
  have hBridge16 : q11EdgeS002G016082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G016082P03LogY) = N3.frac (116508019377) (983003608399) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-116508019377) (983003608399))
  have hInt18 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-116508019377 : Int) * (325880168089779972158066129571365441697313691147968919001186327415735590913553577244079026802910803509417946954102535794572 : Int) * (318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615 : Int) = (-37967652938384102071858489130948037585618787297114956189183960120539988560864845309480825513272834255277905765720136369998830667421644 : Int) * 983003608399 * 324348467202746527305005986755266086093623570930372291277984345723851422238578732223951944771044223696410547765709759660385 := rfl
  have hBridge22 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogH0) = N3.frac (-37967652938384102071858489130948037585618787297114956189183960120539988560864845309480825513272834255277905765720136369998830667421644) (318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-37967652938384102071858489130948037585618787297114956189183960120539988560864845309480825513272834255277905765720136369998830667421644 : Int) * (318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615 : Int) = (-75935305876768204143716978261896075171237574594229912378367920241079977121729690618961651026545668510555811531440272739997661334843288 : Int) * 1 * 318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogH0)) = N3.frac (-75935305876768204143716978261896075171237574594229912378367920241079977121729690618961651026545668510555811531440272739997661334843288) (318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (814069238944394972062024425632638211743344140859789525574706974688624272047580921748283535741146706551451631793236032531603577685098157413659201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800232999368967995252842804033758790529797906936427637963601250365990418879906678297513171218109297358111727604267731059672867870269604068133107873447229199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116508019377 : Int) * (6255612407694798690294339728286596429067625042054742436299662068918922041219902275929290175445392538458211161407715131336020322054721 : Int) * (800232999368967995252842804033758790529797906936427637963601250365990418879906678297513171218109297358111727604267731059672867870269604068133107873447229199 : Int) = (728829011610707229710927154896635691767189864443084371663145216504157678620400767082016140442647523476060483698047749118993155580017214722328817 : Int) * 983003608399 * 814069238944394972062024425632638211743344140859789525574706974688624272047580921748283535741146706551451631793236032531603577685098157413659201 := rfl
  have hBridge32 : ((-q11EdgeS002G016082P03LogY) * q11EdgeS002G016082P03LogP6) = N3.frac (728829011610707229710927154896635691767189864443084371663145216504157678620400767082016140442647523476060483698047749118993155580017214722328817) (800232999368967995252842804033758790529797906936427637963601250365990418879906678297513171218109297358111727604267731059672867870269604068133107873447229199) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (983003608399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-116508019377 : Int) * (-116508019377 : Int) * (966296094125454543343201 : Int) = (13574118579151407468129 : Int) * 983003608399 * 983003608399 := rfl
  have hBridge37 : (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) = N3.frac (13574118579151407468129) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G016082P03LogY ^ 2) = (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogY) := pow_two q11EdgeS002G016082P03LogY
  have hBridge39 : (q11EdgeS002G016082P03LogY ^ 2) = N3.frac (13574118579151407468129) (966296094125454543343201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 966296094125454543343201 - (13574118579151407468129 : Int) * 1) * (966296094125454543343201 : Int) = (952721975546303135875072 : Int) * 1 * 966296094125454543343201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G016082P03LogY ^ 2)) = N3.frac (952721975546303135875072) (966296094125454543343201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (800232999368967995252842804033758790529797906936427637963601250365990418879906678297513171218109297358111727604267731059672867870269604068133107873447229199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (966296094125454543343201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (788991664864542182572340734905903522876058425352652691317889519310763348689138365832721420459455974924059961574814988808489529590997172432835044347874377728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (952721975546303135875072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (728829011610707229710927154896635691767189864443084371663145216504157678620400767082016140442647523476060483698047749118993155580017214722328817 : Int) * 966296094125454543343201 * (788991664864542182572340734905903522876058425352652691317889519310763348689138365832721420459455974924059961574814988808489529590997172432835044347874377728 : Int) = (728829011610707229710927154896635691767189864443084371663145216504157678620400767082016140442647523476060483698047749118993155580017214722328817 : Int) * 800232999368967995252842804033758790529797906936427637963601250365990418879906678297513171218109297358111727604267731059672867870269604068133107873447229199 * (952721975546303135875072 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G016082P03LogY) * q11EdgeS002G016082P03LogP6) / ((1 : Rat) - (q11EdgeS002G016082P03LogY ^ 2))) = N3.frac (728829011610707229710927154896635691767189864443084371663145216504157678620400767082016140442647523476060483698047749118993155580017214722328817) (788991664864542182572340734905903522876058425352652691317889519310763348689138365832721420459455974924059961574814988808489529590997172432835044347874377728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (788991664864542182572340734905903522876058425352652691317889519310763348689138365832721420459455974924059961574814988808489529590997172432835044347874377728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (394495832432271091286170367452951761438029212676326345658944759655381674344569182916360710229727987462029980787407494404244764795498586216417522173937188864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (728829011610707229710927154896635691767189864443084371663145216504157678620400767082016140442647523476060483698047749118993155580017214722328817 : Int) * (394495832432271091286170367452951761438029212676326345658944759655381674344569182916360710229727987462029980787407494404244764795498586216417522173937188864 : Int) = (728829011610707229710927154896635691767189864443084371663145216504157678620400767082016140442647523476060483698047749118993155580017214722328817 : Int) * 1 * 788991664864542182572340734905903522876058425352652691317889519310763348689138365832721420459455974924059961574814988808489529590997172432835044347874377728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G016082P03LogY) * q11EdgeS002G016082P03LogP6) / ((1 : Rat) - (q11EdgeS002G016082P03LogY ^ 2)))) = N3.frac (728829011610707229710927154896635691767189864443084371663145216504157678620400767082016140442647523476060483698047749118993155580017214722328817) (394495832432271091286170367452951761438029212676326345658944759655381674344569182916360710229727987462029980787407494404244764795498586216417522173937188864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G016082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G016082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G016082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G016082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((866495589023 : Int) * 549755813888 - (433247794511 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G016082P03LogUp - q11EdgeS002G016082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (866495589022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (433247794511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (866495589022 : Int) = (1 : Int) * 1099511627776 * (433247794511 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G016082P03LogUp - q11EdgeS002G016082P03LogDown) / q11EdgeS002G016082P03LogDown) = N3.frac (1) (866495589022) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (394495832432271091286170367452951761438029212676326345658944759655381674344569182916360710229727987462029980787407494404244764795498586216417522173937188864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3099610111967844288677052887130335268441658099599707001605994540149427441278757865771405580376434187201664134758201741747637437678917463128994817080935055360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-75935305876768204143716978261896075171237574594229912378367920241079977121729690618961651026545668510555811531440272739997661334843288 : Int) * 394495832432271091286170367452951761438029212676326345658944759655381674344569182916360710229727987462029980787407494404244764795498586216417522173937188864 - (728829011610707229710927154896635691767189864443084371663145216504157678620400767082016140442647523476060483698047749118993155580017214722328817 : Int) * 318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615) * (3099610111967844288677052887130335268441658099599707001605994540149427441278757865771405580376434187201664134758201741747637437678917463128994817080935055360 : Int) = (-738216679889679634000578790957255016375629747511448500445777225850045639275229057792911934219485748868436291001294994681640789190723704241620609418857743937 : Int) * 318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615 * 394495832432271091286170367452951761438029212676326345658944759655381674344569182916360710229727987462029980787407494404244764795498586216417522173937188864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P03LogY) * q11EdgeS002G016082P03LogP6) / ((1 : Rat) - (q11EdgeS002G016082P03LogY ^ 2))))) = N3.frac (-738216679889679634000578790957255016375629747511448500445777225850045639275229057792911934219485748868436291001294994681640789190723704241620609418857743937) (3099610111967844288677052887130335268441658099599707001605994540149427441278757865771405580376434187201664134758201741747637437678917463128994817080935055360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G016082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3099610111967844288677052887130335268441658099599707001605994540149427441278757865771405580376434187201664134758201741747637437678917463128994817080935055360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (295601855465683392398553169930490042537847337684603405151938871397917503478885447098866041219371241302648938632793592619670623557941194832705957134336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-738216679889679634000578790957255016375629747511448500445777225850045639275229057792911934219485748868436291001294994681640789190723704241620609418857743937 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3099610111967844288677052887130335268441658099599707001605994540149427441278757865771405580376434187201664134758201741747637437678917463128994817080935055360) * (295601855465683392398553169930490042537847337684603405151938871397917503478885447098866041219371241302648938632793592619670623557941194832705957134336000000000000000000000 : Int) = (339389356613305634611742463860391869365488470382782704688919852167465118142195865190131570217750181574838704128630208423068165923232022146160301623193127680206562253043599 : Int) * 3099610111967844288677052887130335268441658099599707001605994540149427441278757865771405580376434187201664134758201741747637437678917463128994817080935055360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P03LogY) * q11EdgeS002G016082P03LogP6) / ((1 : Rat) - (q11EdgeS002G016082P03LogY ^ 2))))) + ((q11EdgeS002G016082P03LogK : Rat) * L2.lo)) = N3.frac (339389356613305634611742463860391869365488470382782704688919852167465118142195865190131570217750181574838704128630208423068165923232022146160301623193127680206562253043599) (295601855465683392398553169930490042537847337684603405151938871397917503478885447098866041219371241302648938632793592619670623557941194832705957134336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (394495832432271091286170367452951761438029212676326345658944759655381674344569182916360710229727987462029980787407494404244764795498586216417522173937188864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21697270783774910020739370209912346879091606697197949011241961781045992088951305060399839062635039310411648943307412192233462063752422241902963719566545387520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-75935305876768204143716978261896075171237574594229912378367920241079977121729690618961651026545668510555811531440272739997661334843288 : Int) * 394495832432271091286170367452951761438029212676326345658944759655381674344569182916360710229727987462029980787407494404244764795498586216417522173937188864 + (728829011610707229710927154896635691767189864443084371663145216504157678620400767082016140442647523476060483698047749118993155580017214722328817 : Int) * 318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615) * (21697270783774910020739370209912346879091606697197949011241961781045992088951305060399839062635039310411648943307412192233462063752422241902963719566545387520 : Int) = (-5167516759147586246726873741432583127590778306485748618031701300067373501111146059902139455157378466630362809426698309564700271931976682577542372312548037689 : Int) * 318835713638984542264187265836724164345421764369755683910704087033981073660271048041403539885910031784777310357816840985489503773573615 * 394495832432271091286170367452951761438029212676326345658944759655381674344569182916360710229727987462029980787407494404244764795498586216417522173937188864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P03LogY) * q11EdgeS002G016082P03LogP6) / ((1 : Rat) - (q11EdgeS002G016082P03LogY ^ 2))))) = N3.frac (-5167516759147586246726873741432583127590778306485748618031701300067373501111146059902139455157378466630362809426698309564700271931976682577542372312548037689) (21697270783774910020739370209912346879091606697197949011241961781045992088951305060399839062635039310411648943307412192233462063752422241902963719566545387520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21697270783774910020739370209912346879091606697197949011241961781045992088951305060399839062635039310411648943307412192233462063752422241902963719566545387520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (866495589022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21697270783774910020739370209912346879091606697197949011241961781045992088951305060399839062635039310411648943307412192233462063752422241902963719566545387520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5167516759147586246726873741432583127590778306485748618031701300067373501111146059902139455157378466630362809426698309564700271931976682577542372312548037689 : Int) * 866495589022 + (1 : Int) * 21697270783774910020739370209912346879091606697197949011241961781045992088951305060399839062635039310411648943307412192233462063752422241902963719566545387520) * (21697270783774910020739370209912346879091606697197949011241961781045992088951305060399839062635039310411648943307412192233462063752422241902963719566545387520 : Int) = (-5167516759122545991405707848684254641212933490730109473340597872155938759385075452321726542410709245002959560828500566778329247657860845699667770886746985529 : Int) * 21697270783774910020739370209912346879091606697197949011241961781045992088951305060399839062635039310411648943307412192233462063752422241902963719566545387520 * 866495589022 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P03LogY) * q11EdgeS002G016082P03LogP6) / ((1 : Rat) - (q11EdgeS002G016082P03LogY ^ 2))))) + ((q11EdgeS002G016082P03LogUp - q11EdgeS002G016082P03LogDown) / q11EdgeS002G016082P03LogDown)) = N3.frac (-5167516759122545991405707848684254641212933490730109473340597872155938759385075452321726542410709245002959560828500566778329247657860845699667770886746985529) (21697270783774910020739370209912346879091606697197949011241961781045992088951305060399839062635039310411648943307412192233462063752422241902963719566545387520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G016082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21697270783774910020739370209912346879091606697197949011241961781045992088951305060399839062635039310411648943307412192233462063752422241902963719566545387520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2069212988259783746789872189513430297764931363792223836063572099785422524352198129692062288535598689118542570429555148337694364905588363828941699940352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5167516759122545991405707848684254641212933490730109473340597872155938759385075452321726542410709245002959560828500566778329247657860845699667770886746985529 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 21697270783774910020739370209912346879091606697197949011241961781045992088951305060399839062635039310411648943307412192233462063752422241902963719566545387520) * (2069212988259783746789872189513430297764931363792223836063572099785422524352198129692062288535598689118542570429555148337694364905588363828941699940352000000000000000000000 : Int) = (2375725496303173187727614482357528574970531860797560476128601410449353206066035641043020923365490590557876490185986798718822320474829270186557419739881235126669431964154647 : Int) * 21697270783774910020739370209912346879091606697197949011241961781045992088951305060399839062635039310411648943307412192233462063752422241902963719566545387520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P03LogY) * q11EdgeS002G016082P03LogP6) / ((1 : Rat) - (q11EdgeS002G016082P03LogY ^ 2))))) + ((q11EdgeS002G016082P03LogUp - q11EdgeS002G016082P03LogDown) / q11EdgeS002G016082P03LogDown)) + ((q11EdgeS002G016082P03LogK : Rat) * L2.hi)) = N3.frac (2375725496303173187727614482357528574970531860797560476128601410449353206066035641043020923365490590557876490185986798718822320474829270186557419739881235126669431964154647) (2069212988259783746789872189513430297764931363792223836063572099785422524352198129692062288535598689118542570429555148337694364905588363828941699940352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (295601855465683392398553169930490042537847337684603405151938871397917503478885447098866041219371241302648938632793592619670623557941194832705957134336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1262382278865 : Int) * 295601855465683392398553169930490042537847337684603405151938871397917503478885447098866041219371241302648938632793592619670623557941194832705957134336000000000000000000000 ≤ (339389356613305634611742463860391869365488470382782704688919852167465118142195865190131570217750181574838704128630208423068165923232022146160301623193127680206562253043599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 253272191480073217118703554165266190170938217570700319371587539278948647267302429854453933788688428777139276023578189690334624280485624244126191871880038761045546787405824 rfl
  have hInt115 : (339389356613305634611742463860391869365488470382782704688919852167465118142195865190131570217750181574838704128630208423068165923232022146160301623193127680206562253043599 : Int) * 1099511627776 < ((1262382278865 : Int)+1) * 295601855465683392398553169930490042537847337684603405151938871397917503478885447098866041219371241302648938632793592619670623557941194832705957134336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42329663985610175279849615765223852366909120113903085780351332118968856211583017244412107430682812525509662609215402929335999277455570588579765262455961238954453212594175 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P03LogY) * q11EdgeS002G016082P03LogP6) / ((1 : Rat) - (q11EdgeS002G016082P03LogY ^ 2))))) + ((q11EdgeS002G016082P03LogK : Rat) * L2.lo))) = N3.frac (1262382278865) 1099511627776 := root129_rdn_cert (1262382278865 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2069212988259783746789872189513430297764931363792223836063572099785422524352198129692062288535598689118542570429555148337694364905588363828941699940352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1262382278872 : Int)-1) * 2069212988259783746789872189513430297764931363792223836063572099785422524352198129692062288535598689118542570429555148337694364905588363828941699940352000000000000000000000 < (2375725496303173187727614482357528574970531860797560476128601410449353206066035641043020923365490590557876490185986798718822320474829270186557419739881235126669431964154647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389847198182540621527349521372984607066497999102466157721542810689837051673968612768500831316275341268188514870541075589378605072165376985048809139104688368960806764675071 rfl
  have hInt119 : (2375725496303173187727614482357528574970531860797560476128601410449353206066035641043020923365490590557876490185986798718822320474829270186557419739881235126669431964154647 : Int) * 1099511627776 ≤ (1262382278872 : Int) * 2069212988259783746789872189513430297764931363792223836063572099785422524352198129692062288535598689118542570429555148337694364905588363828941699940352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1679365790077243125262522668140445690698433364689757678342029289095585472678229516923561457219323347850354055559014072748315759833422986843892890801247311631039193235324928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P03LogY) * q11EdgeS002G016082P03LogP6) / ((1 : Rat) - (q11EdgeS002G016082P03LogY ^ 2))))) + ((q11EdgeS002G016082P03LogUp - q11EdgeS002G016082P03LogDown) / q11EdgeS002G016082P03LogDown)) + ((q11EdgeS002G016082P03LogK : Rat) * L2.hi))) = N3.frac (1262382278872) 1099511627776 := root129_rup_cert (1262382278872 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G016082P03LogPositive.lo = N3.frac (1262382278865) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G016082P03LogPositive.hi = N3.frac (157797784859) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1262382278865 : Int) * 1099511627776 = (1262382278865 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G016082P03LogY) * q11EdgeS002G016082P03LogP6) / ((1 : Rat) - (q11EdgeS002G016082P03LogY ^ 2))))) + ((q11EdgeS002G016082P03LogK : Rat) * L2.lo))) = q11EdgeS002G016082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1262382278872 : Int) * 137438953472 = (157797784859 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G016082P03LogY * q11EdgeS002G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G016082P03LogY) * q11EdgeS002G016082P03LogP6) / ((1 : Rat) - (q11EdgeS002G016082P03LogY ^ 2))))) + ((q11EdgeS002G016082P03LogUp - q11EdgeS002G016082P03LogDown) / q11EdgeS002G016082P03LogDown)) + ((q11EdgeS002G016082P03LogK : Rat) * L2.hi))) = q11EdgeS002G016082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G016082P03LogValue : QI := ⟨((1262382278865 : Rat) / 1099511627776), ((157797784859 : Rat) / 137438953472)⟩
theorem q11EdgeS002G016082P03LogValue_exact : logI q11EdgeS002G016082P03LogArgument = q11EdgeS002G016082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G016082P03LogArgument q11EdgeS002G016082P03LogK q11EdgeS002G016082P03LogPositive q11EdgeS002G016082P03LogValue q11EdgeS002G016082P03LogK_exact q11EdgeS002G016082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P03LogArgument = N3.frac (1215763824147722689198410643785464205841) (385676072161941232412666725234501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (385676072161941232412666725234501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385676072161941232412666725234501562499 rfl
  have hInt7 : (0 : Int) * 385676072161941232412666725234501562500 < (1215763824147722689198410643785464205841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1215763824147722689198410643785464205840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G016082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P03LogPositive.lo = N3.frac (1262382278865) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G016082P03LogPositive.hi = N3.frac (157797784859) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G016082P03LogValue.lo = N3.frac (1262382278865) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G016082P03LogValue.hi = N3.frac (157797784859) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1262382278865 : Int) * 1099511627776 = (1262382278865 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G016082P03LogPositive.lo = q11EdgeS002G016082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157797784859 : Int) * 137438953472 = (157797784859 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G016082P03LogPositive.hi = q11EdgeS002G016082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G016082P03AtanMagnitude : Rat := ((34709722171072416279 : Rat) / 3316475682812500000)
def q11EdgeS002G016082P03AtanReduced : Rat := ((3316475682812500000 : Rat) / 34709722171072416279)
def q11EdgeS002G016082P03AtanRatio : Rat := ((3316475682812500000 : Rat) / 34709722171072416279)
def q11EdgeS002G016082P03AtanDown : Rat := ((52528561861 : Rat) / 549755813888)
def q11EdgeS002G016082P03AtanUp : Rat := ((105057123723 : Rat) / 1099511627776)
def q11EdgeS002G016082P03AtanIndex : Nat := 0
theorem q11EdgeS002G016082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G016082P03AtanArgument = q11EdgeS002G016082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G016082P03AtanArgument = N3.frac (34709722171072416279) (3316475682812500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3316475682812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3316475682812499999 rfl
  have hInt5 : (0 : Int) * 3316475682812500000 ≤ (34709722171072416279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34709722171072416279 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G016082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G016082P03AtanMagnitude = N3.frac (34709722171072416279) (3316475682812500000) := rfl
  have hInt8 : (3316475682812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3316475682812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34709722171072416279 : Int) * 3316475682812500000 = (34709722171072416279 : Int) * 3316475682812500000 := rfl
  have hBridge11 : q11EdgeS002G016082P03AtanArgument = q11EdgeS002G016082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G016082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G016082P03AtanMagnitude = q11EdgeS002G016082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G016082P03AtanMagnitude = N3.frac (34709722171072416279) (3316475682812500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3316475682812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3316475682812499999 rfl
  have hInt5 : (1 : Int) * 3316475682812500000 < (34709722171072416279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31393246488259916278 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G016082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3316475682812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34709722171072416279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34709722171072416279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3316475682812500000 * (34709722171072416279 : Int) = (3316475682812500000 : Int) * 1 * (34709722171072416279 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G016082P03AtanMagnitude) = N3.frac (3316475682812500000) (34709722171072416279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G016082P03AtanReduced = N3.frac (3316475682812500000) (34709722171072416279) := rfl
  have hInt14 : (34709722171072416279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34709722171072416279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3316475682812500000 : Int) * 34709722171072416279 = (3316475682812500000 : Int) * 34709722171072416279 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G016082P03AtanMagnitude) = q11EdgeS002G016082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G016082P03AtanIndex_exact : atIdx q11EdgeS002G016082P03AtanReduced = q11EdgeS002G016082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G016082P03AtanReduced = N3.frac (3316475682812500000) (34709722171072416279) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34709722171072416279 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34709722171072416278 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3316475682812500000 : Int) * 8 < (1 : Int) * 34709722171072416279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8177916708572416278 rfl
  have hBridge13 : q11EdgeS002G016082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G016082P03AtanIndex]
theorem q11EdgeS002G016082P03AtanRatio_exact : (q11EdgeS002G016082P03AtanReduced - (q11EdgeS002G016082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G016082P03AtanReduced * ((q11EdgeS002G016082P03AtanIndex : Rat) / 4)) = q11EdgeS002G016082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G016082P03AtanReduced = N3.frac (3316475682812500000) (34709722171072416279) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G016082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G016082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G016082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G016082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34709722171072416279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34709722171072416279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3316475682812500000 : Int) * 1 - (0 : Int) * 34709722171072416279) * (34709722171072416279 : Int) = (3316475682812500000 : Int) * 34709722171072416279 * 1 := rfl
  have hBridge16 : (q11EdgeS002G016082P03AtanReduced - ((q11EdgeS002G016082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (3316475682812500000) (34709722171072416279) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34709722171072416279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3316475682812500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34709722171072416279 * 1 := rfl
  have hBridge22 : (q11EdgeS002G016082P03AtanReduced * ((q11EdgeS002G016082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G016082P03AtanReduced * ((q11EdgeS002G016082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34709722171072416279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34709722171072416279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3316475682812500000 : Int) * 1 * (34709722171072416279 : Int) = (3316475682812500000 : Int) * 34709722171072416279 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P03AtanReduced - ((q11EdgeS002G016082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P03AtanReduced * ((q11EdgeS002G016082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3316475682812500000) (34709722171072416279) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G016082P03AtanRatio = N3.frac (3316475682812500000) (34709722171072416279) := rfl
  have hInt35 : (34709722171072416279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34709722171072416279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3316475682812500000 : Int) * 34709722171072416279 = (3316475682812500000 : Int) * 34709722171072416279 := rfl
  have hBridge38 : ((q11EdgeS002G016082P03AtanReduced - ((q11EdgeS002G016082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G016082P03AtanReduced * ((q11EdgeS002G016082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G016082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G016082P03AtanDown_exact : rdn q11EdgeS002G016082P03AtanRatio = q11EdgeS002G016082P03AtanDown := by
  have hBridge1 : q11EdgeS002G016082P03AtanRatio = N3.frac (3316475682812500000) (34709722171072416279) := rfl
  have hInt2 : 0 < (34709722171072416279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (105057123722 : Int) * 34709722171072416279 ≤ (3316475682812500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6091654355610129562 rfl
  have hInt4 : (3316475682812500000 : Int) * 1099511627776 < ((105057123722 : Int)+1) * 34709722171072416279 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28618067815462286716 rfl
  have hBridge5 : (rdn q11EdgeS002G016082P03AtanRatio) = N3.frac (105057123722) 1099511627776 := root129_rdn_cert (105057123722 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105057123722 : Int) * 549755813888 = (52528561861 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G016082P03AtanRatio) = q11EdgeS002G016082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G016082P03AtanUp_exact : rup q11EdgeS002G016082P03AtanRatio = q11EdgeS002G016082P03AtanUp := by
  have hBridge1 : q11EdgeS002G016082P03AtanRatio = N3.frac (3316475682812500000) (34709722171072416279) := rfl
  have hInt2 : 0 < (34709722171072416279 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((105057123723 : Int)-1) * 34709722171072416279 < (3316475682812500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6091654355610129561 rfl
  have hInt4 : (3316475682812500000 : Int) * 1099511627776 ≤ (105057123723 : Int) * 34709722171072416279 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28618067815462286717 rfl
  have hBridge5 : (rup q11EdgeS002G016082P03AtanRatio) = N3.frac (105057123723) 1099511627776 := root129_rup_cert (105057123723 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G016082P03AtanUp = N3.frac (105057123723) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105057123723 : Int) * 1099511627776 = (105057123723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G016082P03AtanRatio) = q11EdgeS002G016082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G016082P03AtanH0 : Rat := ((8711342793656883529514209469467529040757118475546273149194789975422547572397772053997071224298896056621145266035765960477 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G016082P03AtanH1 : Rat := ((9584525601253711766868965665331209608038898399359406925424225171630166657755350596678448507983323 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G016082P03AtanH2 : Rat := ((19007760100220647322066601107115047222243501120927382650281743566039659117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G016082P03AtanH3 : Rat := ((8979308258399221567229424404005660676984921877199 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G016082P03AtanH4 : Rat := ((3299712755639566096392095 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G016082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G016082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G016082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G016082P03AtanP1 : Rat := ((2759249811184903783321 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G016082P03AtanP2 : Rat := ((7613459520523927179397497813748419317789041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G016082P03AtanP3 : Rat := ((21007436744469554160236469720033536835241069257463966477852385161 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G016082P03AtanP4 : Rat := ((57964765870656427143815754877835597737535517115932046590107001060974479542232579699681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G016082P03AtanP5 : Rat := ((159939269283985901551309243382126332391444265397444549727941923126927853979112154328774956195667678876820601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G016082P03AtanP6 : Rat := ((441312398572889580174319836560347205531408907883688747923100957776959992955634316472028411188394638655450938564119056056692995921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G016082P03AtanH6_exact : hsum (-q11EdgeS002G016082P03AtanDown ^ 2) 6 0 = q11EdgeS002G016082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52528561861 : Int) * (52528561861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03AtanDown ^ 2) = (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) := pow_two q11EdgeS002G016082P03AtanDown
  have hBridge8 : (q11EdgeS002G016082P03AtanDown ^ 2) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P03AtanDown ^ 2)) = N3.frac (-2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G016082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G016082P03AtanH5_exact : hsum (-q11EdgeS002G016082P03AtanDown ^ 2) 5 1 = q11EdgeS002G016082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52528561861 : Int) * (52528561861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03AtanDown ^ 2) = (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) := pow_two q11EdgeS002G016082P03AtanDown
  have hBridge8 : (q11EdgeS002G016082P03AtanDown ^ 2) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P03AtanDown ^ 2)) = N3.frac (-2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2759249811184903783321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH6)) = q11EdgeS002G016082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P03AtanDown ^ 2) 5 0 q11EdgeS002G016082P03AtanH6 q11EdgeS002G016082P03AtanH5 q11EdgeS002G016082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_88bff72676f2e6e4 : q11EdgeS002G016082P03AtanH4 = N3.frac (3299712755639566096392095) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanH4_exact : hsum (-q11EdgeS002G016082P03AtanDown ^ 2) 4 2 = q11EdgeS002G016082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52528561861 : Int) * (52528561861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03AtanDown ^ 2) = (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) := pow_two q11EdgeS002G016082P03AtanDown
  have hBridge8 : (q11EdgeS002G016082P03AtanDown ^ 2) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P03AtanDown ^ 2)) = N3.frac (-2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P03AtanH4 = N3.frac (3299712755639566096392095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_88bff72676f2e6e4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2759249811184903783321 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2759249811184903783321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH5) = N3.frac (-2759249811184903783321) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2759249811184903783321 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3299712755639566096392095 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH5)) = N3.frac (3299712755639566096392095) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3299712755639566096392095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3299712755639566096392095 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH5)) = q11EdgeS002G016082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P03AtanDown ^ 2) 4 1 q11EdgeS002G016082P03AtanH5 q11EdgeS002G016082P03AtanH4 q11EdgeS002G016082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_99c3675364b6adb8 : q11EdgeS002G016082P03AtanH3 = N3.frac (8979308258399221567229424404005660676984921877199) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanH3_exact : hsum (-q11EdgeS002G016082P03AtanDown ^ 2) 3 3 = q11EdgeS002G016082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52528561861 : Int) * (52528561861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03AtanDown ^ 2) = (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) := pow_two q11EdgeS002G016082P03AtanDown
  have hBridge8 : (q11EdgeS002G016082P03AtanDown ^ 2) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P03AtanDown ^ 2)) = N3.frac (-2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P03AtanH3 = N3.frac (8979308258399221567229424404005660676984921877199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_99c3675364b6adb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P03AtanH4 = N3.frac (3299712755639566096392095) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_88bff72676f2e6e4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2759249811184903783321 : Int) * (3299712755639566096392095 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-9104731797962891307982214060905786733737247495 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH4) = N3.frac (-9104731797962891307982214060905786733737247495) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-9104731797962891307982214060905786733737247495 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8979308258399221567229424404005660676984921877199 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH4)) = N3.frac (8979308258399221567229424404005660676984921877199) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8979308258399221567229424404005660676984921877199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8979308258399221567229424404005660676984921877199 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH4)) = q11EdgeS002G016082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P03AtanDown ^ 2) 3 2 q11EdgeS002G016082P03AtanH4 q11EdgeS002G016082P03AtanH3 q11EdgeS002G016082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_581a9a246dd23fd7 : q11EdgeS002G016082P03AtanH2 = N3.frac (19007760100220647322066601107115047222243501120927382650281743566039659117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanH2_exact : hsum (-q11EdgeS002G016082P03AtanDown ^ 2) 2 4 = q11EdgeS002G016082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52528561861 : Int) * (52528561861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03AtanDown ^ 2) = (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) := pow_two q11EdgeS002G016082P03AtanDown
  have hBridge8 : (q11EdgeS002G016082P03AtanDown ^ 2) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P03AtanDown ^ 2)) = N3.frac (-2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P03AtanH2 = N3.frac (19007760100220647322066601107115047222243501120927382650281743566039659117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_581a9a246dd23fd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P03AtanH3 = N3.frac (8979308258399221567229424404005660676984921877199) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_99c3675364b6adb8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2759249811184903783321 : Int) * (8979308258399221567229424404005660676984921877199 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-24776154616559099340508428623373466390194589985785776125754716466397879 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH3) = N3.frac (-24776154616559099340508428623373466390194589985785776125754716466397879) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-24776154616559099340508428623373466390194589985785776125754716466397879 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19007760100220647322066601107115047222243501120927382650281743566039659117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH3)) = N3.frac (19007760100220647322066601107115047222243501120927382650281743566039659117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19007760100220647322066601107115047222243501120927382650281743566039659117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19007760100220647322066601107115047222243501120927382650281743566039659117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH3)) = q11EdgeS002G016082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P03AtanDown ^ 2) 2 3 q11EdgeS002G016082P03AtanH3 q11EdgeS002G016082P03AtanH2 q11EdgeS002G016082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b372bd1d2c75dedf : q11EdgeS002G016082P03AtanH1 = N3.frac (9584525601253711766868965665331209608038898399359406925424225171630166657755350596678448507983323) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanH1_exact : hsum (-q11EdgeS002G016082P03AtanDown ^ 2) 1 5 = q11EdgeS002G016082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52528561861 : Int) * (52528561861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03AtanDown ^ 2) = (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) := pow_two q11EdgeS002G016082P03AtanDown
  have hBridge8 : (q11EdgeS002G016082P03AtanDown ^ 2) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P03AtanDown ^ 2)) = N3.frac (-2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P03AtanH1 = N3.frac (9584525601253711766868965665331209608038898399359406925424225171630166657755350596678448507983323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b372bd1d2c75dedf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P03AtanH2 = N3.frac (19007760100220647322066601107115047222243501120927382650281743566039659117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_581a9a246dd23fd7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2759249811184903783321 : Int) * (19007760100220647322066601107115047222243501120927382650281743566039659117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-52447158467581768936698673050949346516272394866897563985278957411488745669023759870462470187557 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH2) = N3.frac (-52447158467581768936698673050949346516272394866897563985278957411488745669023759870462470187557) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-52447158467581768936698673050949346516272394866897563985278957411488745669023759870462470187557 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9584525601253711766868965665331209608038898399359406925424225171630166657755350596678448507983323 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH2)) = N3.frac (9584525601253711766868965665331209608038898399359406925424225171630166657755350596678448507983323) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9584525601253711766868965665331209608038898399359406925424225171630166657755350596678448507983323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9584525601253711766868965665331209608038898399359406925424225171630166657755350596678448507983323 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH2)) = q11EdgeS002G016082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P03AtanDown ^ 2) 1 4 q11EdgeS002G016082P03AtanH2 q11EdgeS002G016082P03AtanH1 q11EdgeS002G016082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d23cc0afdf9220ba : q11EdgeS002G016082P03AtanH0 = N3.frac (8711342793656883529514209469467529040757118475546273149194789975422547572397772053997071224298896056621145266035765960477) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanH0_exact : hsum (-q11EdgeS002G016082P03AtanDown ^ 2) 0 6 = q11EdgeS002G016082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52528561861 : Int) * (52528561861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G016082P03AtanDown ^ 2) = (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) := pow_two q11EdgeS002G016082P03AtanDown
  have hBridge8 : (q11EdgeS002G016082P03AtanDown ^ 2) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G016082P03AtanDown ^ 2)) = N3.frac (-2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G016082P03AtanH0 = N3.frac (8711342793656883529514209469467529040757118475546273149194789975422547572397772053997071224298896056621145266035765960477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d23cc0afdf9220ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G016082P03AtanH1 = N3.frac (9584525601253711766868965665331209608038898399359406925424225171630166657755350596678448507983323) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b372bd1d2c75dedf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2759249811184903783321 : Int) * (9584525601253711766868965665331209608038898399359406925424225171630166657755350596678448507983323 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-26446100455556180600790463140318756657364505072144303889423569902983687649449371190156460384382835884132557094673555683 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH1) = N3.frac (-26446100455556180600790463140318756657364505072144303889423569902983687649449371190156460384382835884132557094673555683) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-26446100455556180600790463140318756657364505072144303889423569902983687649449371190156460384382835884132557094673555683 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8711342793656883529514209469467529040757118475546273149194789975422547572397772053997071224298896056621145266035765960477 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH1)) = N3.frac (8711342793656883529514209469467529040757118475546273149194789975422547572397772053997071224298896056621145266035765960477) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8711342793656883529514209469467529040757118475546273149194789975422547572397772053997071224298896056621145266035765960477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8711342793656883529514209469467529040757118475546273149194789975422547572397772053997071224298896056621145266035765960477 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G016082P03AtanDown ^ 2)) * q11EdgeS002G016082P03AtanH1)) = q11EdgeS002G016082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G016082P03AtanDown ^ 2) 0 5 q11EdgeS002G016082P03AtanH1 q11EdgeS002G016082P03AtanH0 q11EdgeS002G016082P03AtanH1_exact hBridge33
theorem q11EdgeS002G016082P03AtanP0_exact : (q11EdgeS002G016082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G016082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G016082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G016082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fbf950d1d4f72d15 : q11EdgeS002G016082P03AtanP1 = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanP1_exact : (q11EdgeS002G016082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G016082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G016082P03AtanP1 = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fbf950d1d4f72d15
  have hBridge2 : q11EdgeS002G016082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52528561861 : Int) * (52528561861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P03AtanDown ^ 2) = (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) := pow_two q11EdgeS002G016082P03AtanDown
  have hBridge10 : (q11EdgeS002G016082P03AtanDown ^ 2) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2759249811184903783321 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P03AtanP0 * (q11EdgeS002G016082P03AtanDown ^ 2)) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2759249811184903783321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2759249811184903783321 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P03AtanP0 * (q11EdgeS002G016082P03AtanDown ^ 2)) = q11EdgeS002G016082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P03AtanDown ^ 2) 0 q11EdgeS002G016082P03AtanP0 q11EdgeS002G016082P03AtanP1 q11EdgeS002G016082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_721c0250b8994f47 : q11EdgeS002G016082P03AtanP2 = N3.frac (7613459520523927179397497813748419317789041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanP2_exact : (q11EdgeS002G016082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G016082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G016082P03AtanP2 = N3.frac (7613459520523927179397497813748419317789041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_721c0250b8994f47
  have hBridge2 : q11EdgeS002G016082P03AtanP1 = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fbf950d1d4f72d15
  have hBridge3 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52528561861 : Int) * (52528561861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P03AtanDown ^ 2) = (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) := pow_two q11EdgeS002G016082P03AtanDown
  have hBridge10 : (q11EdgeS002G016082P03AtanDown ^ 2) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2759249811184903783321 : Int) * (2759249811184903783321 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7613459520523927179397497813748419317789041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P03AtanP1 * (q11EdgeS002G016082P03AtanDown ^ 2)) = N3.frac (7613459520523927179397497813748419317789041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7613459520523927179397497813748419317789041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7613459520523927179397497813748419317789041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P03AtanP1 * (q11EdgeS002G016082P03AtanDown ^ 2)) = q11EdgeS002G016082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P03AtanDown ^ 2) 1 q11EdgeS002G016082P03AtanP1 q11EdgeS002G016082P03AtanP2 q11EdgeS002G016082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ef4799a61ca02c25 : q11EdgeS002G016082P03AtanP3 = N3.frac (21007436744469554160236469720033536835241069257463966477852385161) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanP3_exact : (q11EdgeS002G016082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G016082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G016082P03AtanP3 = N3.frac (21007436744469554160236469720033536835241069257463966477852385161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef4799a61ca02c25
  have hBridge2 : q11EdgeS002G016082P03AtanP2 = N3.frac (7613459520523927179397497813748419317789041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_721c0250b8994f47
  have hBridge3 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52528561861 : Int) * (52528561861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P03AtanDown ^ 2) = (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) := pow_two q11EdgeS002G016082P03AtanDown
  have hBridge10 : (q11EdgeS002G016082P03AtanDown ^ 2) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7613459520523927179397497813748419317789041 : Int) * (2759249811184903783321 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (21007436744469554160236469720033536835241069257463966477852385161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P03AtanP2 * (q11EdgeS002G016082P03AtanDown ^ 2)) = N3.frac (21007436744469554160236469720033536835241069257463966477852385161) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21007436744469554160236469720033536835241069257463966477852385161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (21007436744469554160236469720033536835241069257463966477852385161 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P03AtanP2 * (q11EdgeS002G016082P03AtanDown ^ 2)) = q11EdgeS002G016082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P03AtanDown ^ 2) 2 q11EdgeS002G016082P03AtanP2 q11EdgeS002G016082P03AtanP3 q11EdgeS002G016082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e2ec28f4bd8b3a77 : q11EdgeS002G016082P03AtanP4 = N3.frac (57964765870656427143815754877835597737535517115932046590107001060974479542232579699681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanP4_exact : (q11EdgeS002G016082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G016082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G016082P03AtanP4 = N3.frac (57964765870656427143815754877835597737535517115932046590107001060974479542232579699681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e2ec28f4bd8b3a77
  have hBridge2 : q11EdgeS002G016082P03AtanP3 = N3.frac (21007436744469554160236469720033536835241069257463966477852385161) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ef4799a61ca02c25
  have hBridge3 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52528561861 : Int) * (52528561861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P03AtanDown ^ 2) = (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) := pow_two q11EdgeS002G016082P03AtanDown
  have hBridge10 : (q11EdgeS002G016082P03AtanDown ^ 2) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21007436744469554160236469720033536835241069257463966477852385161 : Int) * (2759249811184903783321 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (57964765870656427143815754877835597737535517115932046590107001060974479542232579699681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P03AtanP3 * (q11EdgeS002G016082P03AtanDown ^ 2)) = N3.frac (57964765870656427143815754877835597737535517115932046590107001060974479542232579699681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57964765870656427143815754877835597737535517115932046590107001060974479542232579699681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (57964765870656427143815754877835597737535517115932046590107001060974479542232579699681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P03AtanP3 * (q11EdgeS002G016082P03AtanDown ^ 2)) = q11EdgeS002G016082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P03AtanDown ^ 2) 3 q11EdgeS002G016082P03AtanP3 q11EdgeS002G016082P03AtanP4 q11EdgeS002G016082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0066837fa9563f88 : q11EdgeS002G016082P03AtanP5 = N3.frac (159939269283985901551309243382126332391444265397444549727941923126927853979112154328774956195667678876820601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanP5_exact : (q11EdgeS002G016082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G016082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G016082P03AtanP5 = N3.frac (159939269283985901551309243382126332391444265397444549727941923126927853979112154328774956195667678876820601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0066837fa9563f88
  have hBridge2 : q11EdgeS002G016082P03AtanP4 = N3.frac (57964765870656427143815754877835597737535517115932046590107001060974479542232579699681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e2ec28f4bd8b3a77
  have hBridge3 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52528561861 : Int) * (52528561861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P03AtanDown ^ 2) = (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) := pow_two q11EdgeS002G016082P03AtanDown
  have hBridge10 : (q11EdgeS002G016082P03AtanDown ^ 2) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57964765870656427143815754877835597737535517115932046590107001060974479542232579699681 : Int) * (2759249811184903783321 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (159939269283985901551309243382126332391444265397444549727941923126927853979112154328774956195667678876820601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P03AtanP4 * (q11EdgeS002G016082P03AtanDown ^ 2)) = N3.frac (159939269283985901551309243382126332391444265397444549727941923126927853979112154328774956195667678876820601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159939269283985901551309243382126332391444265397444549727941923126927853979112154328774956195667678876820601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (159939269283985901551309243382126332391444265397444549727941923126927853979112154328774956195667678876820601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P03AtanP4 * (q11EdgeS002G016082P03AtanDown ^ 2)) = q11EdgeS002G016082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P03AtanDown ^ 2) 4 q11EdgeS002G016082P03AtanP4 q11EdgeS002G016082P03AtanP5 q11EdgeS002G016082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0f7e455c37e2d972 : q11EdgeS002G016082P03AtanP6 = N3.frac (441312398572889580174319836560347205531408907883688747923100957776959992955634316472028411188394638655450938564119056056692995921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanP6_exact : (q11EdgeS002G016082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G016082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G016082P03AtanP6 = N3.frac (441312398572889580174319836560347205531408907883688747923100957776959992955634316472028411188394638655450938564119056056692995921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0f7e455c37e2d972
  have hBridge2 : q11EdgeS002G016082P03AtanP5 = N3.frac (159939269283985901551309243382126332391444265397444549727941923126927853979112154328774956195667678876820601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0066837fa9563f88
  have hBridge3 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52528561861 : Int) * (52528561861 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2759249811184903783321 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G016082P03AtanDown ^ 2) = (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanDown) := pow_two q11EdgeS002G016082P03AtanDown
  have hBridge10 : (q11EdgeS002G016082P03AtanDown ^ 2) = N3.frac (2759249811184903783321) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159939269283985901551309243382126332391444265397444549727941923126927853979112154328774956195667678876820601 : Int) * (2759249811184903783321 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (441312398572889580174319836560347205531408907883688747923100957776959992955634316472028411188394638655450938564119056056692995921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G016082P03AtanP5 * (q11EdgeS002G016082P03AtanDown ^ 2)) = N3.frac (441312398572889580174319836560347205531408907883688747923100957776959992955634316472028411188394638655450938564119056056692995921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (441312398572889580174319836560347205531408907883688747923100957776959992955634316472028411188394638655450938564119056056692995921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (441312398572889580174319836560347205531408907883688747923100957776959992955634316472028411188394638655450938564119056056692995921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G016082P03AtanP5 * (q11EdgeS002G016082P03AtanDown ^ 2)) = q11EdgeS002G016082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G016082P03AtanDown ^ 2) 5 q11EdgeS002G016082P03AtanP5 q11EdgeS002G016082P03AtanP6 q11EdgeS002G016082P03AtanP5_exact hBridge19
def q11EdgeS002G016082P03AtanSeries : QI := ⟨((1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019 : Rat) / (45045 * 2 ^ 507)), ((1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G016082P03AtanShifted : QI := ⟨((1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019 : Rat) / (45045 * 2 ^ 507)), ((1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G016082P03AtanPositive : QI := ⟨((531171136744365168541715300897800956359800379807587142792385995756236594124032526977569145811857893950014207723377540288164930400095558303432893304075077789204801507132471 : Rat) / (859165191650390625 * 2 ^ 507)), ((531171136744695637161139724227147292874441031511367679234298106750904342753224344581895926001567131414997082511117891556529896549581593355218310896842931352690057653681097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G016082P03AtanValue : QI := ⟨((202796209007 : Rat) / 137438953472), ((811184836029 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_efb1983ff658bf5d : q11EdgeS002G016082P03AtanSeries.lo = N3.frac (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe02933005c6afbb : q11EdgeS002G016082P03AtanSeries.hi = N3.frac (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanSeries_exact : atser q11EdgeS002G016082P03AtanRatio = q11EdgeS002G016082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G016082P03AtanRatio q11EdgeS002G016082P03AtanDown q11EdgeS002G016082P03AtanUp q11EdgeS002G016082P03AtanH0 q11EdgeS002G016082P03AtanP6 q11EdgeS002G016082P03AtanSeries
    q11EdgeS002G016082P03AtanDown_exact q11EdgeS002G016082P03AtanUp_exact q11EdgeS002G016082P03AtanH0_exact q11EdgeS002G016082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P03AtanDown = N3.frac (52528561861) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G016082P03AtanUp = N3.frac (105057123723) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G016082P03AtanH0 = N3.frac (8711342793656883529514209469467529040757118475546273149194789975422547572397772053997071224298896056621145266035765960477) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d23cc0afdf9220ba
  have hBridge7 : q11EdgeS002G016082P03AtanP6 = N3.frac (441312398572889580174319836560347205531408907883688747923100957776959992955634316472028411188394638655450938564119056056692995921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0f7e455c37e2d972
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (52528561861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52528561861 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G016082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (52528561861 : Int) * (8711342793656883529514209469467529040757118475546273149194789975422547572397772053997071224298896056621145266035765960477 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (457594308828982164888559171395437089948224288118838424885481807562885959770911745436962188118407567864232787747627034493434175567697 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanH0) = N3.frac (457594308828982164888559171395437089948224288118838424885481807562885959770911745436962188118407567864232787747627034493434175567697) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52528561861 : Int) * (441312398572889580174319836560347205531408907883688747923100957776959992955634316472028411188394638655450938564119056056692995921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (23181505628462318429709078698359607645395094196254794988148243931535392030492161421295395673259132301893596491215838351042924759321669168981 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanP6) = N3.frac (23181505628462318429709078698359607645395094196254794988148243931535392030492161421295395673259132301893596491215838351042924759321669168981) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (23181505628462318429709078698359607645395094196254794988148243931535392030492161421295395673259132301893596491215838351042924759321669168981 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (23181505628462318429709078698359607645395094196254794988148243931535392030492161421295395673259132301893596491215838351042924759321669168981 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanP6) / (13 : Rat)) = N3.frac (23181505628462318429709078698359607645395094196254794988148243931535392030492161421295395673259132301893596491215838351042924759321669168981) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((457594308828982164888559171395437089948224288118838424885481807562885959770911745436962188118407567864232787747627034493434175567697 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (23181505628462318429709078698359607645395094196254794988148243931535392030492161421295395673259132301893596491215838351042924759321669168981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanH0) - ((q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanP6) / (13 : Rat))) = N3.frac (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((457594308828982164888559171395437089948224288118838424885481807562885959770911745436962188118407567864232787747627034493434175567697 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (23181505628462318429709078698359607645395094196254794988148243931535392030492161421295395673259132301893596491215838351042924759321669168981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1797892118269298096699810637131084214871795924142558291499395974865370525549671048583051620573333649272181800342851396395454363368902971662715671397079508349 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanH0) + ((q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanP6) / (13 : Rat))) = N3.frac (1797892118269298096699810637131084214871795924142558291499395974865370525549671048583051620573333649272181800342851396395454363368902971662715671397079508349) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((105057123723 : Int) * 549755813888 - (52528561861 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G016082P03AtanUp - q11EdgeS002G016082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1797892118269298096699810637131084214871795924142558291499395974865370525549671048583051620573333649272181800342851396395454363368902971662715671397079508349 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanH0) + ((q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P03AtanUp - q11EdgeS002G016082P03AtanDown)) = N3.frac (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G016082P03AtanSeries.lo = N3.frac (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_efb1983ff658bf5d
  have hBridge52 : q11EdgeS002G016082P03AtanSeries.hi = N3.frac (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe02933005c6afbb
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanH0) - ((q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanP6) / (13 : Rat))) = q11EdgeS002G016082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanH0) + ((q11EdgeS002G016082P03AtanDown * q11EdgeS002G016082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G016082P03AtanUp - q11EdgeS002G016082P03AtanDown)) = q11EdgeS002G016082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_af86ac3629f5c106 : q11EdgeS002G016082P03AtanShifted.lo = N3.frac (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_407bffa8967c47cb : q11EdgeS002G016082P03AtanShifted.hi = N3.frac (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanShifted_exact : atanS q11EdgeS002G016082P03AtanReduced = q11EdgeS002G016082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G016082P03AtanReduced q11EdgeS002G016082P03AtanRatio q11EdgeS002G016082P03AtanIndex q11EdgeS002G016082P03AtanSeries q11EdgeS002G016082P03AtanShifted
    q11EdgeS002G016082P03AtanIndex_exact q11EdgeS002G016082P03AtanRatio_exact q11EdgeS002G016082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P03AtanSeries.lo = N3.frac (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_efb1983ff658bf5d
  have hBridge5 : q11EdgeS002G016082P03AtanSeries.hi = N3.frac (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe02933005c6afbb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G016082P03AtanSeries.lo) = N3.frac (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G016082P03AtanSeries.hi) = N3.frac (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G016082P03AtanShifted.lo = N3.frac (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af86ac3629f5c106
  have hBridge17 : q11EdgeS002G016082P03AtanShifted.hi = N3.frac (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_407bffa8967c47cb
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G016082P03AtanSeries.lo) = q11EdgeS002G016082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G016082P03AtanSeries.hi) = q11EdgeS002G016082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G016082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6f2814f595054905 : q11EdgeS002G016082P03AtanPositive.lo = N3.frac (531171136744365168541715300897800956359800379807587142792385995756236594124032526977569145811857893950014207723377540288164930400095558303432893304075077789204801507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_35c5ed8ca7b96e58 : q11EdgeS002G016082P03AtanPositive.hi = N3.frac (531171136744695637161139724227147292874441031511367679234298106750904342753224344581895926001567131414997082511117891556529896549581593355218310896842931352690057653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G016082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G016082P03AtanPositive_exact : atanP q11EdgeS002G016082P03AtanMagnitude = q11EdgeS002G016082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G016082P03AtanMagnitude q11EdgeS002G016082P03AtanReduced q11EdgeS002G016082P03AtanShifted q11EdgeS002G016082P03AtanPositive
    q11EdgeS002G016082P03AtanReduced_exact q11EdgeS002G016082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P03AtanMagnitude = N3.frac (34709722171072416279) (3316475682812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3316475682812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3316475682812499999 rfl
  have hInt7 : (1 : Int) * 3316475682812500000 < (34709722171072416279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31393246488259916278 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G016082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G016082P03AtanShifted.lo = N3.frac (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_af86ac3629f5c106
  have hBridge24 : q11EdgeS002G016082P03AtanShifted.hi = N3.frac (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_407bffa8967c47cb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1797892118286463521925516675957083244072971848976841202062914483836372811346341564937438381115120659576441443389835576584951892827927074942070351671935690109 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (531171136744365168541715300897800956359800379807587142792385995756236594124032526977569145811857893950014207723377540288164930400095558303432893304075077789204801507132471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P03AtanShifted.hi) = N3.frac (531171136744365168541715300897800956359800379807587142792385995756236594124032526977569145811857893950014207723377540288164930400095558303432893304075077789204801507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1797892118269137448865805393264366330956416292061575703496615929136102658219225508316280309894684072180166114555999273771770237609130244194133572229738470019 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (531171136744695637161139724227147292874441031511367679234298106750904342753224344581895926001567131414997082511117891556529896549581593355218310896842931352690057653681097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P03AtanShifted.lo) = N3.frac (531171136744695637161139724227147292874441031511367679234298106750904342753224344581895926001567131414997082511117891556529896549581593355218310896842931352690057653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G016082P03AtanPositive.lo = N3.frac (531171136744365168541715300897800956359800379807587142792385995756236594124032526977569145811857893950014207723377540288164930400095558303432893304075077789204801507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f2814f595054905
  have hBridge46 : q11EdgeS002G016082P03AtanPositive.hi = N3.frac (531171136744695637161139724227147292874441031511367679234298106750904342753224344581895926001567131414997082511117891556529896549581593355218310896842931352690057653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35c5ed8ca7b96e58
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (531171136744365168541715300897800956359800379807587142792385995756236594124032526977569145811857893950014207723377540288164930400095558303432893304075077789204801507132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (531171136744365168541715300897800956359800379807587142792385995756236594124032526977569145811857893950014207723377540288164930400095558303432893304075077789204801507132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G016082P03AtanShifted.hi) = q11EdgeS002G016082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (531171136744695637161139724227147292874441031511367679234298106750904342753224344581895926001567131414997082511117891556529896549581593355218310896842931352690057653681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (531171136744695637161139724227147292874441031511367679234298106750904342753224344581895926001567131414997082511117891556529896549581593355218310896842931352690057653681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G016082P03AtanShifted.lo) = q11EdgeS002G016082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G016082P03AtanValue_exact : atanI q11EdgeS002G016082P03AtanArgument = q11EdgeS002G016082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G016082P03AtanArgument q11EdgeS002G016082P03AtanMagnitude q11EdgeS002G016082P03AtanPositive q11EdgeS002G016082P03AtanValue
    q11EdgeS002G016082P03AtanMagnitude_exact q11EdgeS002G016082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P03AtanArgument = N3.frac (34709722171072416279) (3316475682812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3316475682812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3316475682812499999 rfl
  have hInt7 : (0 : Int) * 3316475682812500000 ≤ (34709722171072416279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34709722171072416279 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G016082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G016082P03AtanPositive.lo = N3.frac (531171136744365168541715300897800956359800379807587142792385995756236594124032526977569145811857893950014207723377540288164930400095558303432893304075077789204801507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6f2814f595054905
  have hBridge10 : q11EdgeS002G016082P03AtanPositive.hi = N3.frac (531171136744695637161139724227147292874441031511367679234298106750904342753224344581895926001567131414997082511117891556529896549581593355218310896842931352690057653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35c5ed8ca7b96e58
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1622369672056 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (531171136744365168541715300897800956359800379807587142792385995756236594124032526977569145811857893950014207723377540288164930400095558303432893304075077789204801507132471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 261652369795394642105576096291994122223841134769591502427281559848341696348357979921716982634981727294929353331346785370703697844464400207184707393383505742201263275114496 rfl
  have hInt13 : (531171136744365168541715300897800956359800379807587142792385995756236594124032526977569145811857893950014207723377540288164930400095558303432893304075077789204801507132471 : Int) * 1099511627776 < ((1622369672056 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 98332688634004065254639064581050808956819609771448178828272296782249970787991056515580139701005462057760321196304443629809464560587864270567205510091694257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G016082P03AtanPositive.lo) = N3.frac (1622369672056) 1099511627776 := root129_rdn_cert (1622369672056 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1622369672058 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (531171136744695637161139724227147292874441031511367679234298106750904342753224344581895926001567131414997082511117891556529896549581593355218310896842931352690057653681097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 265021401038231081805060746693758601568385786541824250847250454789638034685439730500573629566038995774623790721685701442719881008189088213522951363184447210190240871350271 rfl
  have hInt17 : (531171136744695637161139724227147292874441031511367679234298106750904342753224344581895926001567131414997082511117891556529896549581593355218310896842931352690057653681097 : Int) * 1099511627776 ≤ (1622369672058 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 94963657391167625555154414179286329612274957999215430408303401840953632450909305936723492769948193578065883805965527557793281396863176264228961540290752789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G016082P03AtanPositive.hi) = N3.frac (1622369672058) 1099511627776 := root129_rup_cert (1622369672058 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G016082P03AtanValue.lo = N3.frac (202796209007) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G016082P03AtanValue.hi = N3.frac (811184836029) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1622369672056 : Int) * 137438953472 = (202796209007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G016082P03AtanPositive.lo) = q11EdgeS002G016082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1622369672058 : Int) * 549755813888 = (811184836029 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G016082P03AtanPositive.hi) = q11EdgeS002G016082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G016082P03 : EV := ⟨⟨((-553741298107 : Rat) / 1099511627776), ((-553741298099 : Rat) / 1099511627776)⟩, ⟨((1262382278865 : Rat) / 2199023255552), ((157797784859 : Rat) / 274877906944)⟩, ⟨((202796209007 : Rat) / 137438953472), ((811184836029 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G016082P03AtU_exact : edge q11EdgeS002G016082P03U q11EdgeS002G016082Y = q11EdgeS002G016082P03 := by
  refine q11Edge082_exact q11EdgeS002G016082P03U q11EdgeS002G016082Y q11EdgeS002G016082P03LogArgument q11EdgeS002G016082P03AtanArgument q11EdgeS002G016082P03LogValue q11EdgeS002G016082P03AtanValue q11EdgeS002G016082P03
    q11EdgeS002G016082P03LogArgument_exact q11EdgeS002G016082P03AtanArgument_exact q11EdgeS002G016082P03LogValue_exact q11EdgeS002G016082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G016082P03U = N3.frac (34709722171072416279) (19638637227718761250) := rfl
  have hBridge5 : q11EdgeS002G016082Y = N3.frac (2653180546250000) (15710909782175009) := rfl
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
  have hInt17 : 0 < (19638637227718761250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19638637227718761249 rfl
  have hInt18 : (0 : Int) * 19638637227718761250 ≤ (34709722171072416279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34709722171072416279 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G016082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15710909782175009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15710909782175008 rfl
  have hInt22 : (0 : Int) * 15710909782175009 ≤ (2653180546250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2653180546250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G016082P03LogValue.lo = N3.frac (1262382278865) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G016082P03LogValue.hi = N3.frac (157797784859) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1262382278865 : Int) * (2199023255552 : Int) = (1262382278865 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.lo) = N3.frac (1262382278865) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (157797784859 : Int) * (274877906944 : Int) = (157797784859 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.hi) = N3.frac (157797784859) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G016082P03AtanValue.lo = N3.frac (202796209007) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G016082P03AtanValue.hi = N3.frac (811184836029) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1262382278865 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-936640976687 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.lo) - (1 : Rat)) = N3.frac (-936640976687) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19638637227718761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34709722171072416279 : Int) * (-936640976687 : Int) * (43185819971102814338243624960000 : Int) = (-32510548074847686081767598287673 : Int) * 19638637227718761250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.lo) - (1 : Rat))) = N3.frac (-32510548074847686081767598287673) (43185819971102814338243624960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134955687409696294807011328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2653180546250000 : Int) * (202796209007 : Int) * (134955687409696294807011328 : Int) = (33628434786913839379609375 : Int) * 15710909782175009 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G016082Y * q11EdgeS002G016082P03AtanValue.lo) = N3.frac (33628434786913839379609375) (134955687409696294807011328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134955687409696294807011328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43185819971102814338243624960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32510548074847686081767598287673 : Int) * 134955687409696294807011328 + (33628434786913839379609375 : Int) * 43185819971102814338243624960000) * (43185819971102814338243624960000 : Int) = (-21749448943035257480292598287673 : Int) * 43185819971102814338243624960000 * 134955687409696294807011328 := rfl
  have hBridge57 : ((q11EdgeS002G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P03AtanValue.lo)) = N3.frac (-21749448943035257480292598287673) (43185819971102814338243624960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((157797784859 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-117080122085 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.hi) - (1 : Rat)) = N3.frac (-117080122085) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19638637227718761250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1079645499277570358456090624000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34709722171072416279 : Int) * (-117080122085 : Int) * (1079645499277570358456090624000 : Int) = (-812763701865117950664252284343 : Int) * 19638637227718761250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.hi) - (1 : Rat))) = N3.frac (-812763701865117950664252284343) (1079645499277570358456090624000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15710909782175009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2653180546250000 : Int) * (811184836029 : Int) * (539822749638785179228045312 : Int) = (134513739147821181302578125 : Int) * 15710909782175009 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G016082Y * q11EdgeS002G016082P03AtanValue.hi) = N3.frac (134513739147821181302578125) (539822749638785179228045312) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1079645499277570358456090624000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539822749638785179228045312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1079645499277570358456090624000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-812763701865117950664252284343 : Int) * 539822749638785179228045312 + (134513739147821181302578125 : Int) * 1079645499277570358456090624000) * (1079645499277570358456090624000 : Int) = (-543736223569475588059096034343 : Int) * 1079645499277570358456090624000 * 539822749638785179228045312 := rfl
  have hBridge77 : ((q11EdgeS002G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P03AtanValue.hi)) = N3.frac (-543736223569475588059096034343) (1079645499277570358456090624000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43185819971102814338243624960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-553741298107 : Int) * 43185819971102814338243624960000 ≤ (-21749448943035257480292598287673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25978989704242075723855405514752 rfl
  have hInt80 : (-21749448943035257480292598287673 : Int) * 1099511627776 < ((-553741298107 : Int)+1) * 43185819971102814338243624960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17206830266860738614388219445247 rfl
  have hBridge81 : (rdn ((q11EdgeS002G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P03AtanValue.lo))) = N3.frac (-553741298107) 1099511627776 := root129_rdn_cert (-553741298107 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1079645499277570358456090624000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-553741298099 : Int)-1) * 1079645499277570358456090624000 < (-543736223569475588059096034343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135261652006424781420685688831 rfl
  have hInt84 : (-543736223569475588059096034343 : Int) * 1099511627776 ≤ (-553741298099 : Int) * 1079645499277570358456090624000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 944383847271145577035404935168 rfl
  have hBridge85 : (rup ((q11EdgeS002G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P03AtanValue.hi))) = N3.frac (-553741298099) 1099511627776 := root129_rup_cert (-553741298099 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G016082P03.g.lo = N3.frac (-553741298107) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-553741298107 : Int) * 1099511627776 = (-553741298107 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P03AtanValue.lo))) = q11EdgeS002G016082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G016082P03.g.hi = N3.frac (-553741298099) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-553741298099 : Int) * 1099511627776 = (-553741298099 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G016082Y * q11EdgeS002G016082P03AtanValue.hi))) = q11EdgeS002G016082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G016082P03.l.lo = N3.frac (1262382278865) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1262382278865 : Int) * 2199023255552 = (1262382278865 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.lo) = q11EdgeS002G016082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G016082P03.l.hi = N3.frac (157797784859) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (157797784859 : Int) * 274877906944 = (157797784859 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G016082P03LogValue.hi) = q11EdgeS002G016082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G016082P03.a.lo = N3.frac (202796209007) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (202796209007 : Int) * 137438953472 = (202796209007 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G016082P03AtanValue.lo = q11EdgeS002G016082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G016082P03.a.hi = N3.frac (811184836029) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (811184836029 : Int) * 549755813888 = (811184836029 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G016082P03AtanValue.hi = q11EdgeS002G016082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G016082P03_exact : edge (q11EdgeS002G016082X - pinnedEdge 3) q11EdgeS002G016082Y = q11EdgeS002G016082P03 := by
  rw [q11EdgeS002G016082P03U_exact]
  exact q11EdgeS002G016082P03AtU_exact

end Li2Lean.P0.Q11Data
end
