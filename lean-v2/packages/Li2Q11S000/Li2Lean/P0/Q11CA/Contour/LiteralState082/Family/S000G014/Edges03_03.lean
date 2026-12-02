/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G014.Coordinates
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
def q11EdgeS000G014082P03U : Rat := ((2226630139682725170591 : Rat) / 1250154618572335951250)
def q11EdgeS000G014082P03LogArgument : Rat := ((4958895323012495906887443992856510051289281 : Rat) / 1562886570337742789332789186093242376562500)
def q11EdgeS000G014082P03AtanArgument : Rat := ((742210046560908390197 : Rat) / 10612068962500000000)
theorem q11EdgeS000G014082P03U_exact : q11EdgeS000G014082X - pinnedEdge 3 = q11EdgeS000G014082P03U := by
  have hBridge1 : q11EdgeS000G014082X = N3.frac (12031907105161740560489) (5000618474289343805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000618474289343805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250154618572335951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031907105161740560489 : Int) * 32 - (20 : Int) * 5000618474289343805000) * (1250154618572335951250 : Int) = (2226630139682725170591 : Int) * 5000618474289343805000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G014082X - pinnedEdge 3) = N3.frac (2226630139682725170591) (1250154618572335951250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G014082P03U = N3.frac (2226630139682725170591) (1250154618572335951250) := rfl
  have hInt9 : (1250154618572335951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250154618572335951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226630139682725170591 : Int) * 1250154618572335951250 = (2226630139682725170591 : Int) * 1250154618572335951250 := rfl
  have hBridge12 : (q11EdgeS000G014082X - pinnedEdge 3) = q11EdgeS000G014082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G014082P03LogArgument_exact : q11EdgeS000G014082P03U ^ 2 + q11EdgeS000G014082Y ^ 2 = q11EdgeS000G014082P03LogArgument := by
  have hBridge1 : q11EdgeS000G014082P03U = N3.frac (2226630139682725170591) (1250154618572335951250) := rfl
  have hInt2 : (1250154618572335951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250154618572335951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562886570337742789332789186093242376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226630139682725170591 : Int) * (2226630139682725170591 : Int) * (1562886570337742789332789186093242376562500 : Int) = (4957881778943512204449787742856510051289281 : Int) * 1250154618572335951250 * 1250154618572335951250 := rfl
  have hBridge6 : (q11EdgeS000G014082P03U * q11EdgeS000G014082P03U) = N3.frac (4957881778943512204449787742856510051289281) (1562886570337742789332789186093242376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03U ^ 2) = (q11EdgeS000G014082P03U * q11EdgeS000G014082P03U) := pow_two q11EdgeS000G014082P03U
  have hBridge8 : (q11EdgeS000G014082P03U ^ 2) = N3.frac (4957881778943512204449787742856510051289281) (1562886570337742789332789186093242376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt10 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25468965510000000 : Int) * (25468965510000000 : Int) * (1000247405016155385172985079099675121 : Int) = (648668204149569560100000000000000 : Int) * 1000123694857868761 * 1000123694857868761 := rfl
  have hBridge14 : (q11EdgeS000G014082Y * q11EdgeS000G014082Y) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G014082Y ^ 2) = (q11EdgeS000G014082Y * q11EdgeS000G014082Y) := pow_two q11EdgeS000G014082Y
  have hBridge16 : (q11EdgeS000G014082Y ^ 2) = N3.frac (648668204149569560100000000000000) (1000247405016155385172985079099675121) := hBridge15.trans hBridge14
  have hInt17 : (1562886570337742789332789186093242376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000247405016155385172985079099675121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562886570337742789332789186093242376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4957881778943512204449787742856510051289281 : Int) * 1000247405016155385172985079099675121 + (648668204149569560100000000000000 : Int) * 1562886570337742789332789186093242376562500) * (1562886570337742789332789186093242376562500 : Int) = (4958895323012495906887443992856510051289281 : Int) * 1562886570337742789332789186093242376562500 * 1000247405016155385172985079099675121 := rfl
  have hBridge21 : ((q11EdgeS000G014082P03U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = N3.frac (4958895323012495906887443992856510051289281) (1562886570337742789332789186093242376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G014082P03LogArgument = N3.frac (4958895323012495906887443992856510051289281) (1562886570337742789332789186093242376562500) := rfl
  have hInt23 : (1562886570337742789332789186093242376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562886570337742789332789186093242376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4958895323012495906887443992856510051289281 : Int) * 1562886570337742789332789186093242376562500 = (4958895323012495906887443992856510051289281 : Int) * 1562886570337742789332789186093242376562500 := rfl
  have hBridge26 : ((q11EdgeS000G014082P03U ^ 2) + (q11EdgeS000G014082Y ^ 2)) = q11EdgeS000G014082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G014082P03AtanArgument_exact : q11EdgeS000G014082P03U / q11EdgeS000G014082Y = q11EdgeS000G014082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G014082P03U = N3.frac (2226630139682725170591) (1250154618572335951250) := rfl
  have hBridge2 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
  have hInt3 : (1250154618572335951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10612068962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (25468965510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226630139682725170591 : Int) * 1000123694857868761 * (10612068962500000000 : Int) = (742210046560908390197 : Int) * 1250154618572335951250 * (25468965510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G014082P03U / q11EdgeS000G014082Y) = N3.frac (742210046560908390197) (10612068962500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G014082P03AtanArgument = N3.frac (742210046560908390197) (10612068962500000000) := rfl
  have hInt10 : (10612068962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10612068962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (742210046560908390197 : Int) * 10612068962500000000 = (742210046560908390197 : Int) * 10612068962500000000 := rfl
  have hBridge13 : (q11EdgeS000G014082P03U / q11EdgeS000G014082Y) = q11EdgeS000G014082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G014082P03LogK : Int := 2
def q11EdgeS000G014082P03LogDown : Rat := ((109020289205 : Rat) / 137438953472)
def q11EdgeS000G014082P03LogUp : Rat := ((872162313641 : Rat) / 1099511627776)
def q11EdgeS000G014082P03LogY : Rat := ((-28418664267 : Rat) / 246459242677)
theorem q11EdgeS000G014082P03LogK_exact : logRed q11EdgeS000G014082P03LogArgument = q11EdgeS000G014082P03LogK := by
  have hBridge1 : q11EdgeS000G014082P03LogArgument = N3.frac (4958895323012495906887443992856510051289281) (1562886570337742789332789186093242376562500) := rfl
  have hInt2 : (1562886570337742789332789186093242376562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (520712511210562308636046656967012689199621 : Int) * 4958895323012495906887443992856510051289281 + (-1652172899481847740248703662588631814070177 : Int) * 1562886570337742789332789186093242376562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G014082P03LogArgument.num = (4958895323012495906887443992856510051289281 : Int) ∧ q11EdgeS000G014082P03LogArgument.den = (1562886570337742789332789186093242376562500 : Nat) := N3.canonical hInt2 (520712511210562308636046656967012689199621) (-1652172899481847740248703662588631814070177) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4958895323012495906887443992856510051289281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4958895323012495906887443992856510051289281 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4958895323012495906887443992856510051289281 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562886570337742789332789186093242376562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562886570337742789332789186093242376562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562886570337742789332789186093242376562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562886570337742789332789186093242376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125773140675485578665578372186484753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4958895323012495906887443992856510051289281 : Int) * 1 * (3125773140675485578665578372186484753125000 : Int) = (4958895323012495906887443992856510051289281 : Int) * 1562886570337742789332789186093242376562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G014082P03LogArgument / pow2z (1 : Int)) = N3.frac (4958895323012495906887443992856510051289281) (3125773140675485578665578372186484753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3125773140675485578665578372186484753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125773140675485578665578372186484753124999 rfl
  have hInt41 : (4 : Int) * 3125773140675485578665578372186484753125000 < (4958895323012495906887443992856510051289281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2373593406335545406000018489823591141367842 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G014082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G014082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G014082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4958895323012495906887443992856510051289281 : Int) - (Nat.log2 1562886570337742789332789186093242376562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G014082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G014082P03LogDown_exact : rdn (q11EdgeS000G014082P03LogArgument / pow2z q11EdgeS000G014082P03LogK) = q11EdgeS000G014082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G014082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P03LogArgument = N3.frac (4958895323012495906887443992856510051289281) (1562886570337742789332789186093242376562500) := rfl
  have hInt10 : (1562886570337742789332789186093242376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958895323012495906887443992856510051289281 : Int) * 1 * (6251546281350971157331156744372969506250000 : Int) = (4958895323012495906887443992856510051289281 : Int) * 1562886570337742789332789186093242376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P03LogArgument / pow2z q11EdgeS000G014082P03LogK) = N3.frac (4958895323012495906887443992856510051289281) (6251546281350971157331156744372969506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6251546281350971157331156744372969506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872162313640 : Int) * 6251546281350971157331156744372969506250000 ≤ (4958895323012495906887443992856510051289281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5661297131500760371875146843414159520669056 rfl
  have hInt18 : (4958895323012495906887443992856510051289281 : Int) * 1099511627776 < ((872162313640 : Int)+1) * 6251546281350971157331156744372969506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590249149850210785456009900958809985580943 rfl
  have hBridge19 : (rdn (q11EdgeS000G014082P03LogArgument / pow2z q11EdgeS000G014082P03LogK)) = N3.frac (872162313640) 1099511627776 := root129_rdn_cert (872162313640 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P03LogDown = N3.frac (109020289205) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872162313640 : Int) * 137438953472 = (109020289205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G014082P03LogArgument / pow2z q11EdgeS000G014082P03LogK)) = q11EdgeS000G014082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P03LogUp_exact : rup (q11EdgeS000G014082P03LogArgument / pow2z q11EdgeS000G014082P03LogK) = q11EdgeS000G014082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G014082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G014082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G014082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P03LogArgument = N3.frac (4958895323012495906887443992856510051289281) (1562886570337742789332789186093242376562500) := rfl
  have hInt10 : (1562886570337742789332789186093242376562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251546281350971157331156744372969506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4958895323012495906887443992856510051289281 : Int) * 1 * (6251546281350971157331156744372969506250000 : Int) = (4958895323012495906887443992856510051289281 : Int) * 1562886570337742789332789186093242376562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P03LogArgument / pow2z q11EdgeS000G014082P03LogK) = N3.frac (4958895323012495906887443992856510051289281) (6251546281350971157331156744372969506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6251546281350971157331156744372969506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872162313641 : Int)-1) * 6251546281350971157331156744372969506250000 < (4958895323012495906887443992856510051289281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5661297131500760371875146843414159520669055 rfl
  have hInt18 : (4958895323012495906887443992856510051289281 : Int) * 1099511627776 ≤ (872162313641 : Int) * 6251546281350971157331156744372969506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590249149850210785456009900958809985580944 rfl
  have hBridge19 : (rup (q11EdgeS000G014082P03LogArgument / pow2z q11EdgeS000G014082P03LogK)) = N3.frac (872162313641) 1099511627776 := root129_rup_cert (872162313641 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G014082P03LogUp = N3.frac (872162313641) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872162313641 : Int) * 1099511627776 = (872162313641 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G014082P03LogArgument / pow2z q11EdgeS000G014082P03LogK)) = q11EdgeS000G014082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G014082P03LogY_exact : logCoordinate q11EdgeS000G014082P03LogDown = q11EdgeS000G014082P03LogY := by
  have hBridge1 : q11EdgeS000G014082P03LogDown = N3.frac (109020289205) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((109020289205 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-28418664267 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G014082P03LogDown - (1 : Rat)) = N3.frac (-28418664267) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((109020289205 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (246459242677 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G014082P03LogDown + (1 : Rat)) = N3.frac (246459242677) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-28418664267 : Int) * 137438953472 * (246459242677 : Int) = (-28418664267 : Int) * 137438953472 * (246459242677 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G014082P03LogDown - (1 : Rat)) / (q11EdgeS000G014082P03LogDown + (1 : Rat))) = N3.frac (-28418664267) (246459242677) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G014082P03LogDown = ((q11EdgeS000G014082P03LogDown - (1 : Rat)) / (q11EdgeS000G014082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G014082P03LogDown = N3.frac (-28418664267) (246459242677) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt23 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-28418664267 : Int) * 246459242677 = (-28418664267 : Int) * 246459242677 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G014082P03LogDown = q11EdgeS000G014082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G014082P03LogH0 : Rat := ((45682487355163109114530722216097607630329867138309567190734149004544079435082835774990459383022850315320789662719604 : Rat) / 45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695)
def q11EdgeS000G014082P03LogH1 : Rat := ((754757434857606072914505093876363955108221884200839705175436834655560009454789712600671074743 : Rat) / 2246181372560224994876393846853131039751722795762158958783869351926141736362823452002512063365)
def q11EdgeS000G014082P03LogH2 : Rat := ((2488920984444909098201517424505174757597538308047189917153379706882464 : Rat) / 12326317423189040551828839319197919455067021331929688957551512119010895)
def q11EdgeS000G014082P03LogH3 : Rat := ((41009980061940955599883013200075256720966041991 : Rat) / 284099954219163420622246587829575515812592250557)
def q11EdgeS000G014082P03LogH4 : Rat := ((675432325618608323215220 : Rat) / 6013473671791117434506571)
def q11EdgeS000G014082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P03LogP1 : Rat := ((807620478720462647289 : Rat) / 60742158300920378126329)
def q11EdgeS000G014082P03LogP2 : Rat := ((652250837648669259688441594422674019049521 : Rat) / 3689609795054070397691514127656824880683016241)
def q11EdgeS000G014082P03LogP3 : Rat := ((526771133747641028762313334505852567775575037061737115247398569 : Rat) / 224114862239800737305978896712689444637582206035085253773663856709289)
def q11EdgeS000G014082P03LogP4 : Rat := ((425431155213390704556684586840358200718228839800196929762208530732422841192250329441 : Rat) / 13613220439758939362887235435473521453040744216740357325962844557128131735532263345469770081)
def q11EdgeS000G014082P03LogP5 : Rat := ((343586913236038049139083304826016452351263600227296439990444245765807776420543775229097402138245235535449 : Rat) / 826896390937162418942246577898144554308858715618893520414099036758918002842315140575737829616137894517461202562649)
def q11EdgeS000G014082P03LogP6 : Rat := ((277487827349775113155785873726082139233446495540829561456803872472611939616467492489895804289913536010914678871582921943247761 : Rat) / 50227471476764862355159818035844396037539449624357894856085183908638603449014572855675577091361522049347156520826067208525262019858885521)
theorem q11EdgeS000G014082P03LogH6_exact : hsum (q11EdgeS000G014082P03LogY ^ 2) 6 0 = q11EdgeS000G014082P03LogH6 := by
  have hBridge1 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt2 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge6 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge8 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G014082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G014082P03LogH5_exact : hsum (q11EdgeS000G014082P03LogY ^ 2) 5 1 = q11EdgeS000G014082P03LogH5 := by
  have hBridge1 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt2 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge6 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge8 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (807620478720462647289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 60742158300920378126329 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH6)) = q11EdgeS000G014082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P03LogY ^ 2) 5 0 q11EdgeS000G014082P03LogH6 q11EdgeS000G014082P03LogH5 q11EdgeS000G014082P03LogH6_exact hBridge32
theorem q11EdgeS000G014082P03LogH4_exact : hsum (q11EdgeS000G014082P03LogY ^ 2) 4 2 = q11EdgeS000G014082P03LogH4 := by
  have hBridge1 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt2 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge6 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge8 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P03LogH4 = N3.frac (675432325618608323215220) (6013473671791117434506571) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (668163741310124159389619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (807620478720462647289 : Int) * (1 : Int) * (668163741310124159389619 : Int) = (807620478720462647289 : Int) * 60742158300920378126329 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH5) = N3.frac (807620478720462647289) (668163741310124159389619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (668163741310124159389619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6013473671791117434506571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 668163741310124159389619 + (807620478720462647289 : Int) * 9) * (6013473671791117434506571 : Int) = (675432325618608323215220 : Int) * 9 * 668163741310124159389619 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH5)) = N3.frac (675432325618608323215220) (6013473671791117434506571) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6013473671791117434506571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6013473671791117434506571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (675432325618608323215220 : Int) * 6013473671791117434506571 = (675432325618608323215220 : Int) * 6013473671791117434506571 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH5)) = q11EdgeS000G014082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P03LogY ^ 2) 4 1 q11EdgeS000G014082P03LogH5 q11EdgeS000G014082P03LogH4 q11EdgeS000G014082P03LogH5_exact hBridge32
theorem q11EdgeS000G014082P03LogH3_exact : hsum (q11EdgeS000G014082P03LogY ^ 2) 3 3 = q11EdgeS000G014082P03LogH3 := by
  have hBridge1 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt2 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge6 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge8 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P03LogH3 = N3.frac (41009980061940955599883013200075256720966041991) (284099954219163420622246587829575515812592250557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P03LogH4 = N3.frac (675432325618608323215220) (6013473671791117434506571) := rfl
  have hInt19 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6013473671791117434506571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40585707745594774374606655404225073687513178651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (807620478720462647289 : Int) * (675432325618608323215220 : Int) * (40585707745594774374606655404225073687513178651 : Int) = (60610330906597317896622542264311861921837620 : Int) * 60742158300920378126329 * 6013473671791117434506571 := rfl
  have hBridge23 : ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH4) = N3.frac (60610330906597317896622542264311861921837620) (40585707745594774374606655404225073687513178651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40585707745594774374606655404225073687513178651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (284099954219163420622246587829575515812592250557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40585707745594774374606655404225073687513178651 + (60610330906597317896622542264311861921837620 : Int) * 7) * (284099954219163420622246587829575515812592250557 : Int) = (41009980061940955599883013200075256720966041991 : Int) * 7 * 40585707745594774374606655404225073687513178651 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH4)) = N3.frac (41009980061940955599883013200075256720966041991) (284099954219163420622246587829575515812592250557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (284099954219163420622246587829575515812592250557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (284099954219163420622246587829575515812592250557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41009980061940955599883013200075256720966041991 : Int) * 284099954219163420622246587829575515812592250557 = (41009980061940955599883013200075256720966041991 : Int) * 284099954219163420622246587829575515812592250557 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH4)) = q11EdgeS000G014082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P03LogY ^ 2) 3 2 q11EdgeS000G014082P03LogH4 q11EdgeS000G014082P03LogH3 q11EdgeS000G014082P03LogH4_exact hBridge32
theorem q11EdgeS000G014082P03LogH2_exact : hsum (q11EdgeS000G014082P03LogY ^ 2) 2 4 = q11EdgeS000G014082P03LogH2 := by
  have hBridge1 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt2 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge6 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge8 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P03LogH2 = N3.frac (2488920984444909098201517424505174757597538308047189917153379706882464) (12326317423189040551828839319197919455067021331929688957551512119010895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P03LogH3 = N3.frac (41009980061940955599883013200075256720966041991) (284099954219163420622246587829575515812592250557) := rfl
  have hInt19 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (284099954219163420622246587829575515812592250557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2465263484637808110365767863839583891013404266385937791510302423802179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (807620478720462647289 : Int) * (41009980061940955599883013200075256720966041991 : Int) * (2465263484637808110365767863839583891013404266385937791510302423802179 : Int) = (4731499961420197567149912133118173316826808332250425128615456616057 : Int) * 60742158300920378126329 * 284099954219163420622246587829575515812592250557 := rfl
  have hBridge23 : ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH3) = N3.frac (4731499961420197567149912133118173316826808332250425128615456616057) (2465263484637808110365767863839583891013404266385937791510302423802179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2465263484637808110365767863839583891013404266385937791510302423802179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12326317423189040551828839319197919455067021331929688957551512119010895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2465263484637808110365767863839583891013404266385937791510302423802179 + (4731499961420197567149912133118173316826808332250425128615456616057 : Int) * 5) * (12326317423189040551828839319197919455067021331929688957551512119010895 : Int) = (2488920984444909098201517424505174757597538308047189917153379706882464 : Int) * 5 * 2465263484637808110365767863839583891013404266385937791510302423802179 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH3)) = N3.frac (2488920984444909098201517424505174757597538308047189917153379706882464) (12326317423189040551828839319197919455067021331929688957551512119010895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12326317423189040551828839319197919455067021331929688957551512119010895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12326317423189040551828839319197919455067021331929688957551512119010895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2488920984444909098201517424505174757597538308047189917153379706882464 : Int) * 12326317423189040551828839319197919455067021331929688957551512119010895 = (2488920984444909098201517424505174757597538308047189917153379706882464 : Int) * 12326317423189040551828839319197919455067021331929688957551512119010895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH3)) = q11EdgeS000G014082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P03LogY ^ 2) 2 3 q11EdgeS000G014082P03LogH3 q11EdgeS000G014082P03LogH2 q11EdgeS000G014082P03LogH3_exact hBridge32
theorem q11EdgeS000G014082P03LogH1_exact : hsum (q11EdgeS000G014082P03LogY ^ 2) 1 5 = q11EdgeS000G014082P03LogH1 := by
  have hBridge1 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt2 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge6 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge8 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P03LogH1 = N3.frac (754757434857606072914505093876363955108221884200839705175436834655560009454789712600671074743) (2246181372560224994876393846853131039751722795762158958783869351926141736362823452002512063365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P03LogH2 = N3.frac (2488920984444909098201517424505174757597538308047189917153379706882464) (12326317423189040551828839319197919455067021331929688957551512119010895) := rfl
  have hInt19 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12326317423189040551828839319197919455067021331929688957551512119010895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (748727124186741664958797948951043679917240931920719652927956450642047245454274484000837354455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (807620478720462647289 : Int) * (2488920984444909098201517424505174757597538308047189917153379706882464 : Int) * (748727124186741664958797948951043679917240931920719652927956450642047245454274484000837354455 : Int) = (2010103556954802651902381641773425063660317426706684082493461337837588000171742866611240096 : Int) * 60742158300920378126329 * 12326317423189040551828839319197919455067021331929688957551512119010895 := rfl
  have hBridge23 : ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH2) = N3.frac (2010103556954802651902381641773425063660317426706684082493461337837588000171742866611240096) (748727124186741664958797948951043679917240931920719652927956450642047245454274484000837354455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (748727124186741664958797948951043679917240931920719652927956450642047245454274484000837354455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2246181372560224994876393846853131039751722795762158958783869351926141736362823452002512063365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 748727124186741664958797948951043679917240931920719652927956450642047245454274484000837354455 + (2010103556954802651902381641773425063660317426706684082493461337837588000171742866611240096 : Int) * 3) * (2246181372560224994876393846853131039751722795762158958783869351926141736362823452002512063365 : Int) = (754757434857606072914505093876363955108221884200839705175436834655560009454789712600671074743 : Int) * 3 * 748727124186741664958797948951043679917240931920719652927956450642047245454274484000837354455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH2)) = N3.frac (754757434857606072914505093876363955108221884200839705175436834655560009454789712600671074743) (2246181372560224994876393846853131039751722795762158958783869351926141736362823452002512063365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2246181372560224994876393846853131039751722795762158958783869351926141736362823452002512063365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2246181372560224994876393846853131039751722795762158958783869351926141736362823452002512063365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (754757434857606072914505093876363955108221884200839705175436834655560009454789712600671074743 : Int) * 2246181372560224994876393846853131039751722795762158958783869351926141736362823452002512063365 = (754757434857606072914505093876363955108221884200839705175436834655560009454789712600671074743 : Int) * 2246181372560224994876393846853131039751722795762158958783869351926141736362823452002512063365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH2)) = q11EdgeS000G014082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P03LogY ^ 2) 1 4 q11EdgeS000G014082P03LogH2 q11EdgeS000G014082P03LogH1 q11EdgeS000G014082P03LogH2_exact hBridge32
theorem q11EdgeS000G014082P03LogH0_exact : hsum (q11EdgeS000G014082P03LogY ^ 2) 0 6 = q11EdgeS000G014082P03LogH0 := by
  have hBridge1 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt2 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge6 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge8 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G014082P03LogH0 = N3.frac (45682487355163109114530722216097607630329867138309567190734149004544079435082835774990459383022850315320789662719604) (45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G014082P03LogH1 = N3.frac (754757434857606072914505093876363955108221884200839705175436834655560009454789712600671074743) (2246181372560224994876393846853131039751722795762158958783869351926141736362823452002512063365) := rfl
  have hInt19 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2246181372560224994876393846853131039751722795762158958783869351926141736362823452002512063365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (807620478720462647289 : Int) * (754757434857606072914505093876363955108221884200839705175436834655560009454789712600671074743 : Int) * (45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695 : Int) = (203185853619176072707160431699657143342637779270423567958701982803589278755503043324878754135266116860423521773909 : Int) * 60742158300920378126329 * 2246181372560224994876393846853131039751722795762158958783869351926141736362823452002512063365 := rfl
  have hBridge23 : ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH1) = N3.frac (203185853619176072707160431699657143342637779270423567958701982803589278755503043324878754135266116860423521773909) (45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695 + (203185853619176072707160431699657143342637779270423567958701982803589278755503043324878754135266116860423521773909 : Int) * 1) * (45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695 : Int) = (45682487355163109114530722216097607630329867138309567190734149004544079435082835774990459383022850315320789662719604 : Int) * 1 * 45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH1)) = N3.frac (45682487355163109114530722216097607630329867138309567190734149004544079435082835774990459383022850315320789662719604) (45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45682487355163109114530722216097607630329867138309567190734149004544079435082835774990459383022850315320789662719604 : Int) * 45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695 = (45682487355163109114530722216097607630329867138309567190734149004544079435082835774990459383022850315320789662719604 : Int) * 45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G014082P03LogY ^ 2) * q11EdgeS000G014082P03LogH1)) = q11EdgeS000G014082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G014082P03LogY ^ 2) 0 5 q11EdgeS000G014082P03LogH1 q11EdgeS000G014082P03LogH0 q11EdgeS000G014082P03LogH1_exact hBridge32
theorem q11EdgeS000G014082P03LogP0_exact : (q11EdgeS000G014082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P03LogP0 := by
  have hBridge1 : q11EdgeS000G014082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G014082P03LogP1_exact : (q11EdgeS000G014082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P03LogP1 := by
  have hBridge1 : q11EdgeS000G014082P03LogP1 = N3.frac (807620478720462647289) (60742158300920378126329) := rfl
  have hBridge2 : q11EdgeS000G014082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt4 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge8 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge10 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (807620478720462647289 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 1 * 60742158300920378126329 := rfl
  have hBridge15 : (q11EdgeS000G014082P03LogP0 * (q11EdgeS000G014082P03LogY ^ 2)) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (807620478720462647289 : Int) * 60742158300920378126329 = (807620478720462647289 : Int) * 60742158300920378126329 := rfl
  have hBridge19 : (q11EdgeS000G014082P03LogP0 * (q11EdgeS000G014082P03LogY ^ 2)) = q11EdgeS000G014082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P03LogY ^ 2) 0 q11EdgeS000G014082P03LogP0 q11EdgeS000G014082P03LogP1 q11EdgeS000G014082P03LogP0_exact hBridge19
theorem q11EdgeS000G014082P03LogP2_exact : (q11EdgeS000G014082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P03LogP2 := by
  have hBridge1 : q11EdgeS000G014082P03LogP2 = N3.frac (652250837648669259688441594422674019049521) (3689609795054070397691514127656824880683016241) := rfl
  have hBridge2 : q11EdgeS000G014082P03LogP1 = N3.frac (807620478720462647289) (60742158300920378126329) := rfl
  have hBridge3 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt4 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge8 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge10 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge9.trans hBridge8
  have hInt11 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3689609795054070397691514127656824880683016241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (807620478720462647289 : Int) * (807620478720462647289 : Int) * (3689609795054070397691514127656824880683016241 : Int) = (652250837648669259688441594422674019049521 : Int) * 60742158300920378126329 * 60742158300920378126329 := rfl
  have hBridge15 : (q11EdgeS000G014082P03LogP1 * (q11EdgeS000G014082P03LogY ^ 2)) = N3.frac (652250837648669259688441594422674019049521) (3689609795054070397691514127656824880683016241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3689609795054070397691514127656824880683016241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3689609795054070397691514127656824880683016241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (652250837648669259688441594422674019049521 : Int) * 3689609795054070397691514127656824880683016241 = (652250837648669259688441594422674019049521 : Int) * 3689609795054070397691514127656824880683016241 := rfl
  have hBridge19 : (q11EdgeS000G014082P03LogP1 * (q11EdgeS000G014082P03LogY ^ 2)) = q11EdgeS000G014082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P03LogY ^ 2) 1 q11EdgeS000G014082P03LogP1 q11EdgeS000G014082P03LogP2 q11EdgeS000G014082P03LogP1_exact hBridge19
theorem q11EdgeS000G014082P03LogP3_exact : (q11EdgeS000G014082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P03LogP3 := by
  have hBridge1 : q11EdgeS000G014082P03LogP3 = N3.frac (526771133747641028762313334505852567775575037061737115247398569) (224114862239800737305978896712689444637582206035085253773663856709289) := rfl
  have hBridge2 : q11EdgeS000G014082P03LogP2 = N3.frac (652250837648669259688441594422674019049521) (3689609795054070397691514127656824880683016241) := rfl
  have hBridge3 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt4 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge8 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge10 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge9.trans hBridge8
  have hInt11 : (3689609795054070397691514127656824880683016241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224114862239800737305978896712689444637582206035085253773663856709289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (652250837648669259688441594422674019049521 : Int) * (807620478720462647289 : Int) * (224114862239800737305978896712689444637582206035085253773663856709289 : Int) = (526771133747641028762313334505852567775575037061737115247398569 : Int) * 3689609795054070397691514127656824880683016241 * 60742158300920378126329 := rfl
  have hBridge15 : (q11EdgeS000G014082P03LogP2 * (q11EdgeS000G014082P03LogY ^ 2)) = N3.frac (526771133747641028762313334505852567775575037061737115247398569) (224114862239800737305978896712689444637582206035085253773663856709289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224114862239800737305978896712689444637582206035085253773663856709289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (224114862239800737305978896712689444637582206035085253773663856709289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (526771133747641028762313334505852567775575037061737115247398569 : Int) * 224114862239800737305978896712689444637582206035085253773663856709289 = (526771133747641028762313334505852567775575037061737115247398569 : Int) * 224114862239800737305978896712689444637582206035085253773663856709289 := rfl
  have hBridge19 : (q11EdgeS000G014082P03LogP2 * (q11EdgeS000G014082P03LogY ^ 2)) = q11EdgeS000G014082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P03LogY ^ 2) 2 q11EdgeS000G014082P03LogP2 q11EdgeS000G014082P03LogP3 q11EdgeS000G014082P03LogP2_exact hBridge19
theorem q11EdgeS000G014082P03LogP4_exact : (q11EdgeS000G014082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P03LogP4 := by
  have hBridge1 : q11EdgeS000G014082P03LogP4 = N3.frac (425431155213390704556684586840358200718228839800196929762208530732422841192250329441) (13613220439758939362887235435473521453040744216740357325962844557128131735532263345469770081) := rfl
  have hBridge2 : q11EdgeS000G014082P03LogP3 = N3.frac (526771133747641028762313334505852567775575037061737115247398569) (224114862239800737305978896712689444637582206035085253773663856709289) := rfl
  have hBridge3 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt4 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge8 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge10 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge9.trans hBridge8
  have hInt11 : (224114862239800737305978896712689444637582206035085253773663856709289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13613220439758939362887235435473521453040744216740357325962844557128131735532263345469770081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (526771133747641028762313334505852567775575037061737115247398569 : Int) * (807620478720462647289 : Int) * (13613220439758939362887235435473521453040744216740357325962844557128131735532263345469770081 : Int) = (425431155213390704556684586840358200718228839800196929762208530732422841192250329441 : Int) * 224114862239800737305978896712689444637582206035085253773663856709289 * 60742158300920378126329 := rfl
  have hBridge15 : (q11EdgeS000G014082P03LogP3 * (q11EdgeS000G014082P03LogY ^ 2)) = N3.frac (425431155213390704556684586840358200718228839800196929762208530732422841192250329441) (13613220439758939362887235435473521453040744216740357325962844557128131735532263345469770081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13613220439758939362887235435473521453040744216740357325962844557128131735532263345469770081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13613220439758939362887235435473521453040744216740357325962844557128131735532263345469770081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (425431155213390704556684586840358200718228839800196929762208530732422841192250329441 : Int) * 13613220439758939362887235435473521453040744216740357325962844557128131735532263345469770081 = (425431155213390704556684586840358200718228839800196929762208530732422841192250329441 : Int) * 13613220439758939362887235435473521453040744216740357325962844557128131735532263345469770081 := rfl
  have hBridge19 : (q11EdgeS000G014082P03LogP3 * (q11EdgeS000G014082P03LogY ^ 2)) = q11EdgeS000G014082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P03LogY ^ 2) 3 q11EdgeS000G014082P03LogP3 q11EdgeS000G014082P03LogP4 q11EdgeS000G014082P03LogP3_exact hBridge19
theorem q11EdgeS000G014082P03LogP5_exact : (q11EdgeS000G014082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P03LogP5 := by
  have hBridge1 : q11EdgeS000G014082P03LogP5 = N3.frac (343586913236038049139083304826016452351263600227296439990444245765807776420543775229097402138245235535449) (826896390937162418942246577898144554308858715618893520414099036758918002842315140575737829616137894517461202562649) := rfl
  have hBridge2 : q11EdgeS000G014082P03LogP4 = N3.frac (425431155213390704556684586840358200718228839800196929762208530732422841192250329441) (13613220439758939362887235435473521453040744216740357325962844557128131735532263345469770081) := rfl
  have hBridge3 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt4 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge8 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge10 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge9.trans hBridge8
  have hInt11 : (13613220439758939362887235435473521453040744216740357325962844557128131735532263345469770081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (826896390937162418942246577898144554308858715618893520414099036758918002842315140575737829616137894517461202562649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (425431155213390704556684586840358200718228839800196929762208530732422841192250329441 : Int) * (807620478720462647289 : Int) * (826896390937162418942246577898144554308858715618893520414099036758918002842315140575737829616137894517461202562649 : Int) = (343586913236038049139083304826016452351263600227296439990444245765807776420543775229097402138245235535449 : Int) * 13613220439758939362887235435473521453040744216740357325962844557128131735532263345469770081 * 60742158300920378126329 := rfl
  have hBridge15 : (q11EdgeS000G014082P03LogP4 * (q11EdgeS000G014082P03LogY ^ 2)) = N3.frac (343586913236038049139083304826016452351263600227296439990444245765807776420543775229097402138245235535449) (826896390937162418942246577898144554308858715618893520414099036758918002842315140575737829616137894517461202562649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (826896390937162418942246577898144554308858715618893520414099036758918002842315140575737829616137894517461202562649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (826896390937162418942246577898144554308858715618893520414099036758918002842315140575737829616137894517461202562649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (343586913236038049139083304826016452351263600227296439990444245765807776420543775229097402138245235535449 : Int) * 826896390937162418942246577898144554308858715618893520414099036758918002842315140575737829616137894517461202562649 = (343586913236038049139083304826016452351263600227296439990444245765807776420543775229097402138245235535449 : Int) * 826896390937162418942246577898144554308858715618893520414099036758918002842315140575737829616137894517461202562649 := rfl
  have hBridge19 : (q11EdgeS000G014082P03LogP4 * (q11EdgeS000G014082P03LogY ^ 2)) = q11EdgeS000G014082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P03LogY ^ 2) 4 q11EdgeS000G014082P03LogP4 q11EdgeS000G014082P03LogP5 q11EdgeS000G014082P03LogP4_exact hBridge19
theorem q11EdgeS000G014082P03LogP6_exact : (q11EdgeS000G014082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P03LogP6 := by
  have hBridge1 : q11EdgeS000G014082P03LogP6 = N3.frac (277487827349775113155785873726082139233446495540829561456803872472611939616467492489895804289913536010914678871582921943247761) (50227471476764862355159818035844396037539449624357894856085183908638603449014572855675577091361522049347156520826067208525262019858885521) := rfl
  have hBridge2 : q11EdgeS000G014082P03LogP5 = N3.frac (343586913236038049139083304826016452351263600227296439990444245765807776420543775229097402138245235535449) (826896390937162418942246577898144554308858715618893520414099036758918002842315140575737829616137894517461202562649) := rfl
  have hBridge3 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hInt4 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge8 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge10 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge9.trans hBridge8
  have hInt11 : (826896390937162418942246577898144554308858715618893520414099036758918002842315140575737829616137894517461202562649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50227471476764862355159818035844396037539449624357894856085183908638603449014572855675577091361522049347156520826067208525262019858885521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (343586913236038049139083304826016452351263600227296439990444245765807776420543775229097402138245235535449 : Int) * (807620478720462647289 : Int) * (50227471476764862355159818035844396037539449624357894856085183908638603449014572855675577091361522049347156520826067208525262019858885521 : Int) = (277487827349775113155785873726082139233446495540829561456803872472611939616467492489895804289913536010914678871582921943247761 : Int) * 826896390937162418942246577898144554308858715618893520414099036758918002842315140575737829616137894517461202562649 * 60742158300920378126329 := rfl
  have hBridge15 : (q11EdgeS000G014082P03LogP5 * (q11EdgeS000G014082P03LogY ^ 2)) = N3.frac (277487827349775113155785873726082139233446495540829561456803872472611939616467492489895804289913536010914678871582921943247761) (50227471476764862355159818035844396037539449624357894856085183908638603449014572855675577091361522049347156520826067208525262019858885521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50227471476764862355159818035844396037539449624357894856085183908638603449014572855675577091361522049347156520826067208525262019858885521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50227471476764862355159818035844396037539449624357894856085183908638603449014572855675577091361522049347156520826067208525262019858885521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (277487827349775113155785873726082139233446495540829561456803872472611939616467492489895804289913536010914678871582921943247761 : Int) * 50227471476764862355159818035844396037539449624357894856085183908638603449014572855675577091361522049347156520826067208525262019858885521 = (277487827349775113155785873726082139233446495540829561456803872472611939616467492489895804289913536010914678871582921943247761 : Int) * 50227471476764862355159818035844396037539449624357894856085183908638603449014572855675577091361522049347156520826067208525262019858885521 := rfl
  have hBridge19 : (q11EdgeS000G014082P03LogP5 * (q11EdgeS000G014082P03LogY ^ 2)) = q11EdgeS000G014082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P03LogY ^ 2) 5 q11EdgeS000G014082P03LogP5 q11EdgeS000G014082P03LogP6 q11EdgeS000G014082P03LogP5_exact hBridge19
def q11EdgeS000G014082P03LogPositive : QI := ⟨((634774737829 : Rat) / 549755813888), ((1269549475663 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082P03LogPositive_exact : logPos q11EdgeS000G014082P03LogArgument q11EdgeS000G014082P03LogK = q11EdgeS000G014082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G014082P03LogArgument q11EdgeS000G014082P03LogK q11EdgeS000G014082P03LogDown q11EdgeS000G014082P03LogUp q11EdgeS000G014082P03LogY q11EdgeS000G014082P03LogH0 q11EdgeS000G014082P03LogP6 q11EdgeS000G014082P03LogPositive
    q11EdgeS000G014082P03LogDown_exact q11EdgeS000G014082P03LogUp_exact q11EdgeS000G014082P03LogY_exact q11EdgeS000G014082P03LogH0_exact q11EdgeS000G014082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P03LogDown = N3.frac (109020289205) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G014082P03LogUp = N3.frac (872162313641) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082P03LogY = N3.frac (-28418664267) (246459242677) := rfl
  have hBridge7 : q11EdgeS000G014082P03LogH0 = N3.frac (45682487355163109114530722216097607630329867138309567190734149004544079435082835774990459383022850315320789662719604) (45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695) := rfl
  have hBridge8 : q11EdgeS000G014082P03LogP6 = N3.frac (277487827349775113155785873726082139233446495540829561456803872472611939616467492489895804289913536010914678871582921943247761) (50227471476764862355159818035844396037539449624357894856085183908638603449014572855675577091361522049347156520826067208525262019858885521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (109020289205 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109020289204 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G014082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (246459242677 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246459242676 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-28418664267 : Int) * 1 < (0 : Int) * 246459242677 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28418664266 rfl
  have hBridge16 : q11EdgeS000G014082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G014082P03LogY) = N3.frac (28418664267) (246459242677) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-28418664267) (246459242677))
  have hInt18 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-28418664267 : Int) * (45682487355163109114530722216097607630329867138309567190734149004544079435082835774990459383022850315320789662719604 : Int) * (11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515 : Int) = (-1298235271027853186949736245916316134148241940666335643907552133812090450868198131223750620334226342700496607830152592235190268 : Int) * 246459242677 * 45479301501543933041823561784397950486987229359039143622775447021740490156327332731665580628887584198460366140945695 := rfl
  have hBridge22 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogH0) = N3.frac (-1298235271027853186949736245916316134148241940666335643907552133812090450868198131223750620334226342700496607830152592235190268) (11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1298235271027853186949736245916316134148241940666335643907552133812090450868198131223750620334226342700496607830152592235190268 : Int) * (11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515 : Int) = (-2596470542055706373899472491832632268296483881332671287815104267624180901736396262447501240668452685400993215660305184470380536 : Int) * 1 * 11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogH0)) = N3.frac (-2596470542055706373899472491832632268296483881332671287815104267624180901736396262447501240668452685400993215660305184470380536) (11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (50227471476764862355159818035844396037539449624357894856085183908638603449014572855675577091361522049347156520826067208525262019858885521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12379024581744086778056835356415335487626432416930638898636748331123336964131051807946443951141891163100137218386174702653439515437412259914900579717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28418664267 : Int) * (277487827349775113155785873726082139233446495540829561456803872472611939616467492489895804289913536010914678871582921943247761 : Int) * (12379024581744086778056835356415335487626432416930638898636748331123336964131051807946443951141891163100137218386174702653439515437412259914900579717 : Int) = (7885833403632519318726213613962784636140464694082547897709752674664641864536066413589692751926991114352998706433633465556025347458456187 : Int) * 246459242677 * 50227471476764862355159818035844396037539449624357894856085183908638603449014572855675577091361522049347156520826067208525262019858885521 := rfl
  have hBridge32 : ((-q11EdgeS000G014082P03LogY) * q11EdgeS000G014082P03LogP6) = N3.frac (7885833403632519318726213613962784636140464694082547897709752674664641864536066413589692751926991114352998706433633465556025347458456187) (12379024581744086778056835356415335487626432416930638898636748331123336964131051807946443951141891163100137218386174702653439515437412259914900579717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (246459242677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-28418664267 : Int) * (-28418664267 : Int) * (60742158300920378126329 : Int) = (807620478720462647289 : Int) * 246459242677 * 246459242677 := rfl
  have hBridge37 : (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) = N3.frac (807620478720462647289) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G014082P03LogY ^ 2) = (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogY) := pow_two q11EdgeS000G014082P03LogY
  have hBridge39 : (q11EdgeS000G014082P03LogY ^ 2) = N3.frac (807620478720462647289) (60742158300920378126329) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 60742158300920378126329 - (807620478720462647289 : Int) * 1) * (60742158300920378126329 : Int) = (59934537822199915479040 : Int) * 1 * 60742158300920378126329 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G014082P03LogY ^ 2)) = N3.frac (59934537822199915479040) (60742158300920378126329) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (12379024581744086778056835356415335487626432416930638898636748331123336964131051807946443951141891163100137218386174702653439515437412259914900579717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (60742158300920378126329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (12214434550068359358383956276978189944050933774804046313948124549883205727271673074801902115122871004289416833993133105938234475354019440160061521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (59934537822199915479040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7885833403632519318726213613962784636140464694082547897709752674664641864536066413589692751926991114352998706433633465556025347458456187 : Int) * 60742158300920378126329 * (12214434550068359358383956276978189944050933774804046313948124549883205727271673074801902115122871004289416833993133105938234475354019440160061521920 : Int) = (7885833403632519318726213613962784636140464694082547897709752674664641864536066413589692751926991114352998706433633465556025347458456187 : Int) * 12379024581744086778056835356415335487626432416930638898636748331123336964131051807946443951141891163100137218386174702653439515437412259914900579717 * (59934537822199915479040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G014082P03LogY) * q11EdgeS000G014082P03LogP6) / ((1 : Rat) - (q11EdgeS000G014082P03LogY ^ 2))) = N3.frac (7885833403632519318726213613962784636140464694082547897709752674664641864536066413589692751926991114352998706433633465556025347458456187) (12214434550068359358383956276978189944050933774804046313948124549883205727271673074801902115122871004289416833993133105938234475354019440160061521920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (12214434550068359358383956276978189944050933774804046313948124549883205727271673074801902115122871004289416833993133105938234475354019440160061521920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (6107217275034179679191978138489094972025466887402023156974062274941602863635836537400951057561435502144708416996566552969117237677009720080030760960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7885833403632519318726213613962784636140464694082547897709752674664641864536066413589692751926991114352998706433633465556025347458456187 : Int) * (6107217275034179679191978138489094972025466887402023156974062274941602863635836537400951057561435502144708416996566552969117237677009720080030760960 : Int) = (7885833403632519318726213613962784636140464694082547897709752674664641864536066413589692751926991114352998706433633465556025347458456187 : Int) * 1 * 12214434550068359358383956276978189944050933774804046313948124549883205727271673074801902115122871004289416833993133105938234475354019440160061521920 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G014082P03LogY) * q11EdgeS000G014082P03LogP6) / ((1 : Rat) - (q11EdgeS000G014082P03LogY ^ 2)))) = N3.frac (7885833403632519318726213613962784636140464694082547897709752674664641864536066413589692751926991114352998706433633465556025347458456187) (6107217275034179679191978138489094972025466887402023156974062274941602863635836537400951057561435502144708416996566552969117237677009720080030760960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G014082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G014082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G014082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G014082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((872162313641 : Int) * 137438953472 - (109020289205 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS000G014082P03LogUp - q11EdgeS000G014082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872162313640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (109020289205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (872162313640 : Int) = (1 : Int) * 1099511627776 * (109020289205 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G014082P03LogUp - q11EdgeS000G014082P03LogDown) / q11EdgeS000G014082P03LogDown) = N3.frac (1) (872162313640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6107217275034179679191978138489094972025466887402023156974062274941602863635836537400951057561435502144708416996566552969117237677009720080030760960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2596470542055706373899472491832632268296483881332671287815104267624180901736396262447501240668452685400993215660305184470380536 : Int) * 6107217275034179679191978138489094972025466887402023156974062274941602863635836537400951057561435502144708416996566552969117237677009720080030760960 - (7885833403632519318726213613962784636140464694082547897709752674664641864536066413589692751926991114352998706433633465556025347458456187 : Int) * 11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515) * (67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560 : Int) = (-15561826190793309162403229981875506267157719417274245156008115423364956341571285435839641953034062601147449219135430761361092889570178707376596214601 : Int) * 11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515 * 6107217275034179679191978138489094972025466887402023156974062274941602863635836537400951057561435502144708416996566552969117237677009720080030760960 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P03LogY) * q11EdgeS000G014082P03LogP6) / ((1 : Rat) - (q11EdgeS000G014082P03LogY ^ 2))))) = N3.frac (-15561826190793309162403229981875506267157719417274245156008115423364956341571285435839641953034062601147449219135430761361092889570178707376596214601) (67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G014082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6406725885903928420172859146440510243633283210890031311675518515048754835128231230870290911977366497382334955879424293771771394200049106681856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-15561826190793309162403229981875506267157719417274245156008115423364956341571285435839641953034062601147449219135430761361092889570178707376596214601 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560) * (6406725885903928420172859146440510243633283210890031311675518515048754835128231230870290911977366497382334955879424293771771394200049106681856000000000000000000000 : Int) = (7397516573415683037509980624085703823367198893606558846517991674896104907370784474421399984361203404846968664229630144544451546300962497012864774683338590189910279 : Int) * 67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P03LogY) * q11EdgeS000G014082P03LogP6) / ((1 : Rat) - (q11EdgeS000G014082P03LogY ^ 2))))) + ((q11EdgeS000G014082P03LogK : Rat) * L2.lo)) = N3.frac (7397516573415683037509980624085703823367198893606558846517991674896104907370784474421399984361203404846968664229630144544451546300962497012864774683338590189910279) (6406725885903928420172859146440510243633283210890031311675518515048754835128231230870290911977366497382334955879424293771771394200049106681856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6107217275034179679191978138489094972025466887402023156974062274941602863635836537400951057561435502144708416996566552969117237677009720080030760960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2596470542055706373899472491832632268296483881332671287815104267624180901736396262447501240668452685400993215660305184470380536 : Int) * 6107217275034179679191978138489094972025466887402023156974062274941602863635836537400951057561435502144708416996566552969117237677009720080030760960 + (7885833403632519318726213613962784636140464694082547897709752674664641864536066413589692751926991114352998706433633465556025347458456187 : Int) * 11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515) * (67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560 : Int) = (-15561826190619820827523314556863529567650538155279154932738299369615341782728663314819848491935089360605055414619664789819552953327946149732510178487 : Int) * 11208794205549466683731832004437437631413815891199287461667870841808296358355207764761692658623115390520613908497609030283425515 * 6107217275034179679191978138489094972025466887402023156974062274941602863635836537400951057561435502144708416996566552969117237677009720080030760960 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P03LogY) * q11EdgeS000G014082P03LogP6) / ((1 : Rat) - (q11EdgeS000G014082P03LogY ^ 2))))) = N3.frac (-15561826190619820827523314556863529567650538155279154932738299369615341782728663314819848491935089360605055414619664789819552953327946149732510178487) (67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872162313640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15561826190619820827523314556863529567650538155279154932738299369615341782728663314819848491935089360605055414619664789819552953327946149732510178487 : Int) * 872162313640 + (1 : Int) * 67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560) * (67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560 : Int) = (-15561826190542794580258627739076537897741378280871215666345873715429155608521433519042870070013590590681232097832592301578209005681127611816067046583 : Int) * 67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560 * 872162313640 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P03LogY) * q11EdgeS000G014082P03LogP6) / ((1 : Rat) - (q11EdgeS000G014082P03LogY ^ 2))))) + ((q11EdgeS000G014082P03LogUp - q11EdgeS000G014082P03LogDown) / q11EdgeS000G014082P03LogDown)) = N3.frac (-15561826190542794580258627739076537897741378280871215666345873715429155608521433519042870070013590590681232097832592301578209005681127611816067046583) (67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G014082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6406725885903928420172859146440510243633283210890031311675518515048754835128231230870290911977366497382334955879424293771771394200049106681856000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15561826190542794580258627739076537897741378280871215666345873715429155608521433519042870070013590590681232097832592301578209005681127611816067046583 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560) * (6406725885903928420172859146440510243633283210890031311675518515048754835128231230870290911977366497382334955879424293771771394200049106681856000000000000000000000 : Int) = (7397516573439573969810449166456473354842129147155160910559778057519648192979389028296892761806086790914267366905372297791337558288932425728174847319646708422805241 : Int) * 67179390025375976471111759523380044692280135761422254726714685024357631499994201911410461633175790523591792586962232082660289614447106920880338370560 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P03LogY) * q11EdgeS000G014082P03LogP6) / ((1 : Rat) - (q11EdgeS000G014082P03LogY ^ 2))))) + ((q11EdgeS000G014082P03LogUp - q11EdgeS000G014082P03LogDown) / q11EdgeS000G014082P03LogDown)) + ((q11EdgeS000G014082P03LogK : Rat) * L2.hi)) = N3.frac (7397516573439573969810449166456473354842129147155160910559778057519648192979389028296892761806086790914267366905372297791337558288932425728174847319646708422805241) (6406725885903928420172859146440510243633283210890031311675518515048754835128231230870290911977366497382334955879424293771771394200049106681856000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6406725885903928420172859146440510243633283210890031311675518515048754835128231230870290911977366497382334955879424293771771394200049106681856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269549475658 : Int) * 6406725885903928420172859146440510243633283210890031311675518515048754835128231230870290911977366497382334955879424293771771394200049106681856000000000000000000000 ≤ (7397516573415683037509980624085703823367198893606558846517991674896104907370784474421399984361203404846968664229630144544451546300962497012864774683338590189910279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2347605666653222748453345666483107652439869408073471920015419142474739512784362262979430490084671397937348849648757034015540940342897002787840245865235834684309504 rfl
  have hInt115 : (7397516573415683037509980624085703823367198893606558846517991674896104907370784474421399984361203404846968664229630144544451546300962497012864774683338590189910279 : Int) * 1099511627776 < ((1269549475658 : Int)+1) * 6406725885903928420172859146440510243633283210890031311675518515048754835128231230870290911977366497382334955879424293771771394200049106681856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4059120219250705671719513479957402591193413802816559391660099372574015322343868967890860421892695099444986106230667259756230453857152103894015754134764165315690495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P03LogY) * q11EdgeS000G014082P03LogP6) / ((1 : Rat) - (q11EdgeS000G014082P03LogY ^ 2))))) + ((q11EdgeS000G014082P03LogK : Rat) * L2.lo))) = N3.frac (1269549475658) 1099511627776 := root129_rdn_cert (1269549475658 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6406725885903928420172859146440510243633283210890031311675518515048754835128231230870290911977366497382334955879424293771771394200049106681856000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269549475663 : Int)-1) * 6406725885903928420172859146440510243633283210890031311675518515048754835128231230870290911977366497382334955879424293771771394200049106681856000000000000000000000 < (7397516573439573969810449166456473354842129147155160910559778057519648192979389028296892761806086790914267366905372297791337558288932425728174847319646708422805241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2989059985811892417328742754466495893198592328371289914596184462591788035800790302053296779529441070626310651473942502946321415051963032976350963199040172133974015 rfl
  have hInt119 : (7397516573439573969810449166456473354842129147155160910559778057519648192979389028296892761806086790914267366905372297791337558288932425728174847319646708422805241 : Int) * 1099511627776 ≤ (1269549475663 : Int) * 6406725885903928420172859146440510243633283210890031311675518515048754835128231230870290911977366497382334955879424293771771394200049106681856000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3417665900092036002844116391974014350434690882518741397079334052456966799327440928816994132447925426756024304405481790825449979148086073705505036800959827866025984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P03LogY) * q11EdgeS000G014082P03LogP6) / ((1 : Rat) - (q11EdgeS000G014082P03LogY ^ 2))))) + ((q11EdgeS000G014082P03LogUp - q11EdgeS000G014082P03LogDown) / q11EdgeS000G014082P03LogDown)) + ((q11EdgeS000G014082P03LogK : Rat) * L2.hi))) = N3.frac (1269549475663) 1099511627776 := root129_rup_cert (1269549475663 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G014082P03LogPositive.lo = N3.frac (634774737829) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G014082P03LogPositive.hi = N3.frac (1269549475663) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269549475658 : Int) * 549755813888 = (634774737829 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G014082P03LogY) * q11EdgeS000G014082P03LogP6) / ((1 : Rat) - (q11EdgeS000G014082P03LogY ^ 2))))) + ((q11EdgeS000G014082P03LogK : Rat) * L2.lo))) = q11EdgeS000G014082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269549475663 : Int) * 1099511627776 = (1269549475663 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G014082P03LogY * q11EdgeS000G014082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G014082P03LogY) * q11EdgeS000G014082P03LogP6) / ((1 : Rat) - (q11EdgeS000G014082P03LogY ^ 2))))) + ((q11EdgeS000G014082P03LogUp - q11EdgeS000G014082P03LogDown) / q11EdgeS000G014082P03LogDown)) + ((q11EdgeS000G014082P03LogK : Rat) * L2.hi))) = q11EdgeS000G014082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G014082P03LogValue : QI := ⟨((634774737829 : Rat) / 549755813888), ((1269549475663 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G014082P03LogValue_exact : logI q11EdgeS000G014082P03LogArgument = q11EdgeS000G014082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G014082P03LogArgument q11EdgeS000G014082P03LogK q11EdgeS000G014082P03LogPositive q11EdgeS000G014082P03LogValue q11EdgeS000G014082P03LogK_exact q11EdgeS000G014082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P03LogArgument = N3.frac (4958895323012495906887443992856510051289281) (1562886570337742789332789186093242376562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562886570337742789332789186093242376562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562886570337742789332789186093242376562499 rfl
  have hInt7 : (0 : Int) * 1562886570337742789332789186093242376562500 < (4958895323012495906887443992856510051289281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4958895323012495906887443992856510051289280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G014082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P03LogPositive.lo = N3.frac (634774737829) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G014082P03LogPositive.hi = N3.frac (1269549475663) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G014082P03LogValue.lo = N3.frac (634774737829) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G014082P03LogValue.hi = N3.frac (1269549475663) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634774737829 : Int) * 549755813888 = (634774737829 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G014082P03LogPositive.lo = q11EdgeS000G014082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269549475663 : Int) * 1099511627776 = (1269549475663 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G014082P03LogPositive.hi = q11EdgeS000G014082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G014082P03AtanMagnitude : Rat := ((742210046560908390197 : Rat) / 10612068962500000000)
def q11EdgeS000G014082P03AtanReduced : Rat := ((10612068962500000000 : Rat) / 742210046560908390197)
def q11EdgeS000G014082P03AtanRatio : Rat := ((10612068962500000000 : Rat) / 742210046560908390197)
def q11EdgeS000G014082P03AtanDown : Rat := ((3930185691 : Rat) / 274877906944)
def q11EdgeS000G014082P03AtanUp : Rat := ((15720742765 : Rat) / 1099511627776)
def q11EdgeS000G014082P03AtanIndex : Nat := 0
theorem q11EdgeS000G014082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G014082P03AtanArgument = q11EdgeS000G014082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G014082P03AtanArgument = N3.frac (742210046560908390197) (10612068962500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10612068962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10612068962499999999 rfl
  have hInt5 : (0 : Int) * 10612068962500000000 ≤ (742210046560908390197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742210046560908390197 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G014082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G014082P03AtanMagnitude = N3.frac (742210046560908390197) (10612068962500000000) := rfl
  have hInt8 : (10612068962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10612068962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (742210046560908390197 : Int) * 10612068962500000000 = (742210046560908390197 : Int) * 10612068962500000000 := rfl
  have hBridge11 : q11EdgeS000G014082P03AtanArgument = q11EdgeS000G014082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G014082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G014082P03AtanMagnitude = q11EdgeS000G014082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G014082P03AtanMagnitude = N3.frac (742210046560908390197) (10612068962500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10612068962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10612068962499999999 rfl
  have hInt5 : (1 : Int) * 10612068962500000000 < (742210046560908390197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731597977598408390196 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G014082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10612068962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (742210046560908390197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (742210046560908390197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10612068962500000000 * (742210046560908390197 : Int) = (10612068962500000000 : Int) * 1 * (742210046560908390197 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G014082P03AtanMagnitude) = N3.frac (10612068962500000000) (742210046560908390197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G014082P03AtanReduced = N3.frac (10612068962500000000) (742210046560908390197) := rfl
  have hInt14 : (742210046560908390197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (742210046560908390197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10612068962500000000 : Int) * 742210046560908390197 = (10612068962500000000 : Int) * 742210046560908390197 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G014082P03AtanMagnitude) = q11EdgeS000G014082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G014082P03AtanIndex_exact : atIdx q11EdgeS000G014082P03AtanReduced = q11EdgeS000G014082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G014082P03AtanReduced = N3.frac (10612068962500000000) (742210046560908390197) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (742210046560908390197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 742210046560908390196 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10612068962500000000 : Int) * 8 < (1 : Int) * 742210046560908390197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 657313494860908390196 rfl
  have hBridge13 : q11EdgeS000G014082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G014082P03AtanIndex]
theorem q11EdgeS000G014082P03AtanRatio_exact : (q11EdgeS000G014082P03AtanReduced - (q11EdgeS000G014082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G014082P03AtanReduced * ((q11EdgeS000G014082P03AtanIndex : Rat) / 4)) = q11EdgeS000G014082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G014082P03AtanReduced = N3.frac (10612068962500000000) (742210046560908390197) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G014082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G014082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G014082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G014082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (742210046560908390197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (742210046560908390197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10612068962500000000 : Int) * 1 - (0 : Int) * 742210046560908390197) * (742210046560908390197 : Int) = (10612068962500000000 : Int) * 742210046560908390197 * 1 := rfl
  have hBridge16 : (q11EdgeS000G014082P03AtanReduced - ((q11EdgeS000G014082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (10612068962500000000) (742210046560908390197) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (742210046560908390197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10612068962500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 742210046560908390197 * 1 := rfl
  have hBridge22 : (q11EdgeS000G014082P03AtanReduced * ((q11EdgeS000G014082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G014082P03AtanReduced * ((q11EdgeS000G014082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (742210046560908390197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (742210046560908390197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10612068962500000000 : Int) * 1 * (742210046560908390197 : Int) = (10612068962500000000 : Int) * 742210046560908390197 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P03AtanReduced - ((q11EdgeS000G014082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P03AtanReduced * ((q11EdgeS000G014082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10612068962500000000) (742210046560908390197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G014082P03AtanRatio = N3.frac (10612068962500000000) (742210046560908390197) := rfl
  have hInt35 : (742210046560908390197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (742210046560908390197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10612068962500000000 : Int) * 742210046560908390197 = (10612068962500000000 : Int) * 742210046560908390197 := rfl
  have hBridge38 : ((q11EdgeS000G014082P03AtanReduced - ((q11EdgeS000G014082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G014082P03AtanReduced * ((q11EdgeS000G014082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G014082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G014082P03AtanDown_exact : rdn q11EdgeS000G014082P03AtanRatio = q11EdgeS000G014082P03AtanDown := by
  have hBridge1 : q11EdgeS000G014082P03AtanRatio = N3.frac (10612068962500000000) (742210046560908390197) := rfl
  have hInt2 : 0 < (742210046560908390197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15720742764 : Int) * 742210046560908390197 ≤ (10612068962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189038841943623715492 rfl
  have hInt4 : (10612068962500000000 : Int) * 1099511627776 < ((15720742764 : Int)+1) * 742210046560908390197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 553171204617284674704 rfl
  have hBridge5 : (rdn q11EdgeS000G014082P03AtanRatio) = N3.frac (15720742764) 1099511627776 := root129_rdn_cert (15720742764 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15720742764 : Int) * 274877906944 = (3930185691 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G014082P03AtanRatio) = q11EdgeS000G014082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G014082P03AtanUp_exact : rup q11EdgeS000G014082P03AtanRatio = q11EdgeS000G014082P03AtanUp := by
  have hBridge1 : q11EdgeS000G014082P03AtanRatio = N3.frac (10612068962500000000) (742210046560908390197) := rfl
  have hInt2 : 0 < (742210046560908390197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15720742765 : Int)-1) * 742210046560908390197 < (10612068962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189038841943623715491 rfl
  have hInt4 : (10612068962500000000 : Int) * 1099511627776 ≤ (15720742765 : Int) * 742210046560908390197 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 553171204617284674705 rfl
  have hBridge5 : (rup q11EdgeS000G014082P03AtanRatio) = N3.frac (15720742765) 1099511627776 := root129_rup_cert (15720742765 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G014082P03AtanUp = N3.frac (15720742765) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15720742765 : Int) * 1099511627776 = (15720742765 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G014082P03AtanRatio) = q11EdgeS000G014082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G014082P03AtanH0 : Rat := ((948046174321851958096925306818306431098884743950977740444406011499992082657893188308460386652625232353849564954278197 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G014082P03AtanH1 : Rat := ((12546602702453337757015737992706364481733234557323705030121316156680505428943621005608574762569 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G014082P03AtanH2 : Rat := ((33209804993139480196606620327562323789520455959530064992628570118882437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G014082P03AtanH3 : Rat := ((62788915012226069362021710366810719286497488535 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G014082P03AtanH4 : Rat := ((830997483748965887283167 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G014082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G014082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G014082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G014082P03AtanP1 : Rat := ((15446359565741147481 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G014082P03AtanP2 : Rat := ((238590023834163050189989311118592645361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G014082P03AtanP3 : Rat := ((3685347296941232799228136369436021506363005459339431485641 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G014082P03AtanP4 : Rat := ((56925199473186492356987402521344976464887910469117613077671688075719914820321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G014082P03AtanP5 : Rat := ((879287099414377105442126455373689060010549140566474439663803214263341779508188086850980476761401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G014082P03AtanP6 : Rat := ((13581784699072051119969765694783431075113473278795568308386559606922027963901401081674244036295539961882456389180881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G014082P03AtanH6_exact : hsum (-q11EdgeS000G014082P03AtanDown ^ 2) 6 0 = q11EdgeS000G014082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3930185691 : Int) * (3930185691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03AtanDown ^ 2) = (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) := pow_two q11EdgeS000G014082P03AtanDown
  have hBridge8 : (q11EdgeS000G014082P03AtanDown ^ 2) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P03AtanDown ^ 2)) = N3.frac (-15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G014082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G014082P03AtanH5_exact : hsum (-q11EdgeS000G014082P03AtanDown ^ 2) 5 1 = q11EdgeS000G014082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3930185691 : Int) * (3930185691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03AtanDown ^ 2) = (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) := pow_two q11EdgeS000G014082P03AtanDown
  have hBridge8 : (q11EdgeS000G014082P03AtanDown ^ 2) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P03AtanDown ^ 2)) = N3.frac (-15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15446359565741147481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH6)) = q11EdgeS000G014082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P03AtanDown ^ 2) 5 0 q11EdgeS000G014082P03AtanH6 q11EdgeS000G014082P03AtanH5 q11EdgeS000G014082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b618762f9a97cdf7 : q11EdgeS000G014082P03AtanH4 = N3.frac (830997483748965887283167) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanH4_exact : hsum (-q11EdgeS000G014082P03AtanDown ^ 2) 4 2 = q11EdgeS000G014082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3930185691 : Int) * (3930185691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03AtanDown ^ 2) = (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) := pow_two q11EdgeS000G014082P03AtanDown
  have hBridge8 : (q11EdgeS000G014082P03AtanDown ^ 2) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P03AtanDown ^ 2)) = N3.frac (-15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P03AtanH4 = N3.frac (830997483748965887283167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b618762f9a97cdf7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15446359565741147481 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-15446359565741147481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH5) = N3.frac (-15446359565741147481) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-15446359565741147481 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830997483748965887283167 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH5)) = N3.frac (830997483748965887283167) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830997483748965887283167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830997483748965887283167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH5)) = q11EdgeS000G014082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P03AtanDown ^ 2) 4 1 q11EdgeS000G014082P03AtanH5 q11EdgeS000G014082P03AtanH4 q11EdgeS000G014082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2fb49ffb090ac79f : q11EdgeS000G014082P03AtanH3 = N3.frac (62788915012226069362021710366810719286497488535) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanH3_exact : hsum (-q11EdgeS000G014082P03AtanDown ^ 2) 3 3 = q11EdgeS000G014082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3930185691 : Int) * (3930185691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03AtanDown ^ 2) = (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) := pow_two q11EdgeS000G014082P03AtanDown
  have hBridge8 : (q11EdgeS000G014082P03AtanDown ^ 2) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P03AtanDown ^ 2)) = N3.frac (-15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P03AtanH3 = N3.frac (62788915012226069362021710366810719286497488535) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2fb49ffb090ac79f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P03AtanH4 = N3.frac (830997483748965887283167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b618762f9a97cdf7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15446359565741147481 : Int) * (830997483748965887283167 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-1426209548023629220410326995295244906194703 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH4) = N3.frac (-1426209548023629220410326995295244906194703) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-1426209548023629220410326995295244906194703 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62788915012226069362021710366810719286497488535 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH4)) = N3.frac (62788915012226069362021710366810719286497488535) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62788915012226069362021710366810719286497488535 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62788915012226069362021710366810719286497488535 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH4)) = q11EdgeS000G014082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P03AtanDown ^ 2) 3 2 q11EdgeS000G014082P03AtanH4 q11EdgeS000G014082P03AtanH3 q11EdgeS000G014082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c37b1025be952c4a : q11EdgeS000G014082P03AtanH2 = N3.frac (33209804993139480196606620327562323789520455959530064992628570118882437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanH2_exact : hsum (-q11EdgeS000G014082P03AtanDown ^ 2) 2 4 = q11EdgeS000G014082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3930185691 : Int) * (3930185691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03AtanDown ^ 2) = (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) := pow_two q11EdgeS000G014082P03AtanDown
  have hBridge8 : (q11EdgeS000G014082P03AtanDown ^ 2) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P03AtanDown ^ 2)) = N3.frac (-15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P03AtanH2 = N3.frac (33209804993139480196606620327562323789520455959530064992628570118882437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c37b1025be952c4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P03AtanH3 = N3.frac (62788915012226069362021710366810719286497488535) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2fb49ffb090ac79f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-15446359565741147481 : Int) * (62788915012226069362021710366810719286497488535 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-969860158021606084628451929172240080101193807984060818215541630335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH3) = N3.frac (-969860158021606084628451929172240080101193807984060818215541630335) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-969860158021606084628451929172240080101193807984060818215541630335 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33209804993139480196606620327562323789520455959530064992628570118882437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH3)) = N3.frac (33209804993139480196606620327562323789520455959530064992628570118882437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33209804993139480196606620327562323789520455959530064992628570118882437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33209804993139480196606620327562323789520455959530064992628570118882437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH3)) = q11EdgeS000G014082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P03AtanDown ^ 2) 2 3 q11EdgeS000G014082P03AtanH3 q11EdgeS000G014082P03AtanH2 q11EdgeS000G014082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d0c6e50c0303b1a9 : q11EdgeS000G014082P03AtanH1 = N3.frac (12546602702453337757015737992706364481733234557323705030121316156680505428943621005608574762569) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanH1_exact : hsum (-q11EdgeS000G014082P03AtanDown ^ 2) 1 5 = q11EdgeS000G014082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3930185691 : Int) * (3930185691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03AtanDown ^ 2) = (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) := pow_two q11EdgeS000G014082P03AtanDown
  have hBridge8 : (q11EdgeS000G014082P03AtanDown ^ 2) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P03AtanDown ^ 2)) = N3.frac (-15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P03AtanH1 = N3.frac (12546602702453337757015737992706364481733234557323705030121316156680505428943621005608574762569) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d0c6e50c0303b1a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P03AtanH2 = N3.frac (33209804993139480196606620327562323789520455959530064992628570118882437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_c37b1025be952c4a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15446359565741147481 : Int) * (33209804993139480196606620327562323789520455959530064992628570118882437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-512970589032178132629149298468330114603582552820757932436337114161125866177701493717691197 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH2) = N3.frac (-512970589032178132629149298468330114603582552820757932436337114161125866177701493717691197) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-512970589032178132629149298468330114603582552820757932436337114161125866177701493717691197 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12546602702453337757015737992706364481733234557323705030121316156680505428943621005608574762569 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH2)) = N3.frac (12546602702453337757015737992706364481733234557323705030121316156680505428943621005608574762569) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12546602702453337757015737992706364481733234557323705030121316156680505428943621005608574762569 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12546602702453337757015737992706364481733234557323705030121316156680505428943621005608574762569 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH2)) = q11EdgeS000G014082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P03AtanDown ^ 2) 1 4 q11EdgeS000G014082P03AtanH2 q11EdgeS000G014082P03AtanH1 q11EdgeS000G014082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f89908b777a2aeb1 : q11EdgeS000G014082P03AtanH0 = N3.frac (948046174321851958096925306818306431098884743950977740444406011499992082657893188308460386652625232353849564954278197) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanH0_exact : hsum (-q11EdgeS000G014082P03AtanDown ^ 2) 0 6 = q11EdgeS000G014082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3930185691 : Int) * (3930185691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G014082P03AtanDown ^ 2) = (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) := pow_two q11EdgeS000G014082P03AtanDown
  have hBridge8 : (q11EdgeS000G014082P03AtanDown ^ 2) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G014082P03AtanDown ^ 2)) = N3.frac (-15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G014082P03AtanH0 = N3.frac (948046174321851958096925306818306431098884743950977740444406011499992082657893188308460386652625232353849564954278197) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f89908b777a2aeb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G014082P03AtanH1 = N3.frac (12546602702453337757015737992706364481733234557323705030121316156680505428943621005608574762569) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d0c6e50c0303b1a9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-15446359565741147481 : Int) * (12546602702453337757015737992706364481733234557323705030121316156680505428943621005608574762569 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-64599778890197948539095591399276085846482244597070003099798539670597468758442028695395105543050253059921062479563 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH1) = N3.frac (-64599778890197948539095591399276085846482244597070003099798539670597468758442028695395105543050253059921062479563) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-64599778890197948539095591399276085846482244597070003099798539670597468758442028695395105543050253059921062479563 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948046174321851958096925306818306431098884743950977740444406011499992082657893188308460386652625232353849564954278197 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH1)) = N3.frac (948046174321851958096925306818306431098884743950977740444406011499992082657893188308460386652625232353849564954278197) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948046174321851958096925306818306431098884743950977740444406011499992082657893188308460386652625232353849564954278197 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948046174321851958096925306818306431098884743950977740444406011499992082657893188308460386652625232353849564954278197 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G014082P03AtanDown ^ 2)) * q11EdgeS000G014082P03AtanH1)) = q11EdgeS000G014082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G014082P03AtanDown ^ 2) 0 5 q11EdgeS000G014082P03AtanH1 q11EdgeS000G014082P03AtanH0 q11EdgeS000G014082P03AtanH1_exact hBridge33
theorem q11EdgeS000G014082P03AtanP0_exact : (q11EdgeS000G014082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G014082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G014082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G014082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_94cdb626056325a2 : q11EdgeS000G014082P03AtanP1 = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanP1_exact : (q11EdgeS000G014082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G014082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G014082P03AtanP1 = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_94cdb626056325a2
  have hBridge2 : q11EdgeS000G014082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3930185691 : Int) * (3930185691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P03AtanDown ^ 2) = (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) := pow_two q11EdgeS000G014082P03AtanDown
  have hBridge10 : (q11EdgeS000G014082P03AtanDown ^ 2) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15446359565741147481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P03AtanP0 * (q11EdgeS000G014082P03AtanDown ^ 2)) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15446359565741147481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (15446359565741147481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P03AtanP0 * (q11EdgeS000G014082P03AtanDown ^ 2)) = q11EdgeS000G014082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P03AtanDown ^ 2) 0 q11EdgeS000G014082P03AtanP0 q11EdgeS000G014082P03AtanP1 q11EdgeS000G014082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2c572dbc558c6aa1 : q11EdgeS000G014082P03AtanP2 = N3.frac (238590023834163050189989311118592645361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanP2_exact : (q11EdgeS000G014082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G014082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G014082P03AtanP2 = N3.frac (238590023834163050189989311118592645361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2c572dbc558c6aa1
  have hBridge2 : q11EdgeS000G014082P03AtanP1 = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_94cdb626056325a2
  have hBridge3 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3930185691 : Int) * (3930185691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P03AtanDown ^ 2) = (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) := pow_two q11EdgeS000G014082P03AtanDown
  have hBridge10 : (q11EdgeS000G014082P03AtanDown ^ 2) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15446359565741147481 : Int) * (15446359565741147481 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (238590023834163050189989311118592645361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P03AtanP1 * (q11EdgeS000G014082P03AtanDown ^ 2)) = N3.frac (238590023834163050189989311118592645361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238590023834163050189989311118592645361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (238590023834163050189989311118592645361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P03AtanP1 * (q11EdgeS000G014082P03AtanDown ^ 2)) = q11EdgeS000G014082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P03AtanDown ^ 2) 1 q11EdgeS000G014082P03AtanP1 q11EdgeS000G014082P03AtanP2 q11EdgeS000G014082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7d862423d332eacf : q11EdgeS000G014082P03AtanP3 = N3.frac (3685347296941232799228136369436021506363005459339431485641) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanP3_exact : (q11EdgeS000G014082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G014082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G014082P03AtanP3 = N3.frac (3685347296941232799228136369436021506363005459339431485641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7d862423d332eacf
  have hBridge2 : q11EdgeS000G014082P03AtanP2 = N3.frac (238590023834163050189989311118592645361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2c572dbc558c6aa1
  have hBridge3 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3930185691 : Int) * (3930185691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P03AtanDown ^ 2) = (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) := pow_two q11EdgeS000G014082P03AtanDown
  have hBridge10 : (q11EdgeS000G014082P03AtanDown ^ 2) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238590023834163050189989311118592645361 : Int) * (15446359565741147481 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3685347296941232799228136369436021506363005459339431485641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P03AtanP2 * (q11EdgeS000G014082P03AtanDown ^ 2)) = N3.frac (3685347296941232799228136369436021506363005459339431485641) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3685347296941232799228136369436021506363005459339431485641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3685347296941232799228136369436021506363005459339431485641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P03AtanP2 * (q11EdgeS000G014082P03AtanDown ^ 2)) = q11EdgeS000G014082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P03AtanDown ^ 2) 2 q11EdgeS000G014082P03AtanP2 q11EdgeS000G014082P03AtanP3 q11EdgeS000G014082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a7b726cd48b69010 : q11EdgeS000G014082P03AtanP4 = N3.frac (56925199473186492356987402521344976464887910469117613077671688075719914820321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanP4_exact : (q11EdgeS000G014082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G014082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G014082P03AtanP4 = N3.frac (56925199473186492356987402521344976464887910469117613077671688075719914820321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a7b726cd48b69010
  have hBridge2 : q11EdgeS000G014082P03AtanP3 = N3.frac (3685347296941232799228136369436021506363005459339431485641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7d862423d332eacf
  have hBridge3 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3930185691 : Int) * (3930185691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P03AtanDown ^ 2) = (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) := pow_two q11EdgeS000G014082P03AtanDown
  have hBridge10 : (q11EdgeS000G014082P03AtanDown ^ 2) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3685347296941232799228136369436021506363005459339431485641 : Int) * (15446359565741147481 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (56925199473186492356987402521344976464887910469117613077671688075719914820321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P03AtanP3 * (q11EdgeS000G014082P03AtanDown ^ 2)) = N3.frac (56925199473186492356987402521344976464887910469117613077671688075719914820321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56925199473186492356987402521344976464887910469117613077671688075719914820321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (56925199473186492356987402521344976464887910469117613077671688075719914820321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P03AtanP3 * (q11EdgeS000G014082P03AtanDown ^ 2)) = q11EdgeS000G014082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P03AtanDown ^ 2) 3 q11EdgeS000G014082P03AtanP3 q11EdgeS000G014082P03AtanP4 q11EdgeS000G014082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_01c69af2de917351 : q11EdgeS000G014082P03AtanP5 = N3.frac (879287099414377105442126455373689060010549140566474439663803214263341779508188086850980476761401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanP5_exact : (q11EdgeS000G014082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G014082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G014082P03AtanP5 = N3.frac (879287099414377105442126455373689060010549140566474439663803214263341779508188086850980476761401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_01c69af2de917351
  have hBridge2 : q11EdgeS000G014082P03AtanP4 = N3.frac (56925199473186492356987402521344976464887910469117613077671688075719914820321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a7b726cd48b69010
  have hBridge3 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3930185691 : Int) * (3930185691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P03AtanDown ^ 2) = (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) := pow_two q11EdgeS000G014082P03AtanDown
  have hBridge10 : (q11EdgeS000G014082P03AtanDown ^ 2) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56925199473186492356987402521344976464887910469117613077671688075719914820321 : Int) * (15446359565741147481 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (879287099414377105442126455373689060010549140566474439663803214263341779508188086850980476761401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P03AtanP4 * (q11EdgeS000G014082P03AtanDown ^ 2)) = N3.frac (879287099414377105442126455373689060010549140566474439663803214263341779508188086850980476761401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (879287099414377105442126455373689060010549140566474439663803214263341779508188086850980476761401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (879287099414377105442126455373689060010549140566474439663803214263341779508188086850980476761401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P03AtanP4 * (q11EdgeS000G014082P03AtanDown ^ 2)) = q11EdgeS000G014082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P03AtanDown ^ 2) 4 q11EdgeS000G014082P03AtanP4 q11EdgeS000G014082P03AtanP5 q11EdgeS000G014082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0eb4d2195348ab5d : q11EdgeS000G014082P03AtanP6 = N3.frac (13581784699072051119969765694783431075113473278795568308386559606922027963901401081674244036295539961882456389180881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanP6_exact : (q11EdgeS000G014082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G014082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G014082P03AtanP6 = N3.frac (13581784699072051119969765694783431075113473278795568308386559606922027963901401081674244036295539961882456389180881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0eb4d2195348ab5d
  have hBridge2 : q11EdgeS000G014082P03AtanP5 = N3.frac (879287099414377105442126455373689060010549140566474439663803214263341779508188086850980476761401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_01c69af2de917351
  have hBridge3 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3930185691 : Int) * (3930185691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (15446359565741147481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G014082P03AtanDown ^ 2) = (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanDown) := pow_two q11EdgeS000G014082P03AtanDown
  have hBridge10 : (q11EdgeS000G014082P03AtanDown ^ 2) = N3.frac (15446359565741147481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (879287099414377105442126455373689060010549140566474439663803214263341779508188086850980476761401 : Int) * (15446359565741147481 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (13581784699072051119969765694783431075113473278795568308386559606922027963901401081674244036295539961882456389180881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G014082P03AtanP5 * (q11EdgeS000G014082P03AtanDown ^ 2)) = N3.frac (13581784699072051119969765694783431075113473278795568308386559606922027963901401081674244036295539961882456389180881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13581784699072051119969765694783431075113473278795568308386559606922027963901401081674244036295539961882456389180881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (13581784699072051119969765694783431075113473278795568308386559606922027963901401081674244036295539961882456389180881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G014082P03AtanP5 * (q11EdgeS000G014082P03AtanDown ^ 2)) = q11EdgeS000G014082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G014082P03AtanDown ^ 2) 5 q11EdgeS000G014082P03AtanP5 q11EdgeS000G014082P03AtanP6 q11EdgeS000G014082P03AtanP5_exact hBridge19
def q11EdgeS000G014082P03AtanSeries : QI := ⟨((3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701 : Rat) / (5005 * 2 ^ 494)), ((3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G014082P03AtanShifted : QI := ⟨((3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701 : Rat) / (5005 * 2 ^ 494)), ((3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS000G014082P03AtanPositive : QI := ⟨((7599779136821917460275179914375554153134075572562799158640775523554411220393190899892347029736914971619184255688689282657270908851107869102896112967306700859958900257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7599779136826358168081697644618798873650969051505285483351711530554527827176828527498724318532568534933054347308237036573964433139913626548387777524623761676592466399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS000G014082P03AtanValue : QI := ⟨((855694577275 : Rat) / 549755813888), ((213923644319 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_14a9ea6e1b19ecb6 : q11EdgeS000G014082P03AtanSeries.lo = N3.frac (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e635bd0139945e3 : q11EdgeS000G014082P03AtanSeries.hi = N3.frac (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanSeries_exact : atser q11EdgeS000G014082P03AtanRatio = q11EdgeS000G014082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G014082P03AtanRatio q11EdgeS000G014082P03AtanDown q11EdgeS000G014082P03AtanUp q11EdgeS000G014082P03AtanH0 q11EdgeS000G014082P03AtanP6 q11EdgeS000G014082P03AtanSeries
    q11EdgeS000G014082P03AtanDown_exact q11EdgeS000G014082P03AtanUp_exact q11EdgeS000G014082P03AtanH0_exact q11EdgeS000G014082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P03AtanDown = N3.frac (3930185691) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G014082P03AtanUp = N3.frac (15720742765) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G014082P03AtanH0 = N3.frac (948046174321851958096925306818306431098884743950977740444406011499992082657893188308460386652625232353849564954278197) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f89908b777a2aeb1
  have hBridge7 : q11EdgeS000G014082P03AtanP6 = N3.frac (13581784699072051119969765694783431075113473278795568308386559606922027963901401081674244036295539961882456389180881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0eb4d2195348ab5d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (3930185691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3930185691 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G014082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3930185691 : Int) * (948046174321851958096925306818306431098884743950977740444406011499992082657893188308460386652625232353849564954278197 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (3725997508727034194332867431953092672358114226734331520954116487391650329875341056896279505862475075782649808949879239082679127 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanH0) = N3.frac (3725997508727034194332867431953092672358114226734331520954116487391650329875341056896279505862475075782649808949879239082679127) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3930185691 : Int) * (13581784699072051119969765694783431075113473278795568308386559606922027963901401081674244036295539961882456389180881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (53378935882535716289725697486260514155295718881633196279833931863843538856427151066048036234690815805309115524690225716973771 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanP6) = N3.frac (53378935882535716289725697486260514155295718881633196279833931863843538856427151066048036234690815805309115524690225716973771) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (53378935882535716289725697486260514155295718881633196279833931863843538856427151066048036234690815805309115524690225716973771 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (53378935882535716289725697486260514155295718881633196279833931863843538856427151066048036234690815805309115524690225716973771 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanP6) / (13 : Rat)) = N3.frac (53378935882535716289725697486260514155295718881633196279833931863843538856427151066048036234690815805309115524690225716973771) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3725997508727034194332867431953092672358114226734331520954116487391650329875341056896279505862475075782649808949879239082679127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (53378935882535716289725697486260514155295718881633196279833931863843538856427151066048036234690815805309115524690225716973771 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanH0) - ((q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanP6) / (13 : Rat))) = N3.frac (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3725997508727034194332867431953092672358114226734331520954116487391650329875341056896279505862475075782649808949879239082679127 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (53378935882535716289725697486260514155295718881633196279833931863843538856427151066048036234690815805309115524690225716973771 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3659869356097415690588983850891576891268590472871304256350923014334054772243445373188374572096875559695619090268928997786257449198381494046620689367371 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanH0) + ((q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanP6) / (13 : Rat))) = N3.frac (3659869356097415690588983850891576891268590472871304256350923014334054772243445373188374572096875559695619090268928997786257449198381494046620689367371) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((15720742765 : Int) * 274877906944 - (3930185691 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G014082P03AtanUp - q11EdgeS000G014082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((3659869356097415690588983850891576891268590472871304256350923014334054772243445373188374572096875559695619090268928997786257449198381494046620689367371 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanH0) + ((q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P03AtanUp - q11EdgeS000G014082P03AtanDown)) = N3.frac (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G014082P03AtanSeries.lo = N3.frac (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14a9ea6e1b19ecb6
  have hBridge52 : q11EdgeS000G014082P03AtanSeries.hi = N3.frac (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e635bd0139945e3
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanH0) - ((q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanP6) / (13 : Rat))) = q11EdgeS000G014082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanH0) + ((q11EdgeS000G014082P03AtanDown * q11EdgeS000G014082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G014082P03AtanUp - q11EdgeS000G014082P03AtanDown)) = q11EdgeS000G014082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8fb1d2174bed8451 : q11EdgeS000G014082P03AtanShifted.lo = N3.frac (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_618af6eefd81cb7b : q11EdgeS000G014082P03AtanShifted.hi = N3.frac (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanShifted_exact : atanS q11EdgeS000G014082P03AtanReduced = q11EdgeS000G014082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G014082P03AtanReduced q11EdgeS000G014082P03AtanRatio q11EdgeS000G014082P03AtanIndex q11EdgeS000G014082P03AtanSeries q11EdgeS000G014082P03AtanShifted
    q11EdgeS000G014082P03AtanIndex_exact q11EdgeS000G014082P03AtanRatio_exact q11EdgeS000G014082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P03AtanSeries.lo = N3.frac (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_14a9ea6e1b19ecb6
  have hBridge5 : q11EdgeS000G014082P03AtanSeries.hi = N3.frac (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e635bd0139945e3
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G014082P03AtanSeries.lo) = N3.frac (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G014082P03AtanSeries.hi) = N3.frac (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G014082P03AtanShifted.lo = N3.frac (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8fb1d2174bed8451
  have hBridge17 : q11EdgeS000G014082P03AtanShifted.hi = N3.frac (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_618af6eefd81cb7b
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G014082P03AtanSeries.lo) = q11EdgeS000G014082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G014082P03AtanSeries.hi) = q11EdgeS000G014082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G014082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1bd45b56e9728449 : q11EdgeS000G014082P03AtanPositive.lo = N3.frac (7599779136821917460275179914375554153134075572562799158640775523554411220393190899892347029736914971619184255688689282657270908851107869102896112967306700859958900257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1b2d35f6ad439ec3 : q11EdgeS000G014082P03AtanPositive.hi = N3.frac (7599779136826358168081697644618798873650969051505285483351711530554527827176828527498724318532568534933054347308237036573964433139913626548387777524623761676592466399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G014082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G014082P03AtanPositive_exact : atanP q11EdgeS000G014082P03AtanMagnitude = q11EdgeS000G014082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G014082P03AtanMagnitude q11EdgeS000G014082P03AtanReduced q11EdgeS000G014082P03AtanShifted q11EdgeS000G014082P03AtanPositive
    q11EdgeS000G014082P03AtanReduced_exact q11EdgeS000G014082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P03AtanMagnitude = N3.frac (742210046560908390197) (10612068962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10612068962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10612068962499999999 rfl
  have hInt7 : (1 : Int) * 10612068962500000000 < (742210046560908390197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731597977598408390196 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G014082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G014082P03AtanShifted.lo = N3.frac (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8fb1d2174bed8451
  have hBridge24 : q11EdgeS000G014082P03AtanShifted.hi = N3.frac (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_618af6eefd81cb7b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (3659869356330236670755352650072336293411276085315462657006284735403421712844987749956858194896721077060251835589352448707176631314051297640298535977291 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7599779136821917460275179914375554153134075572562799158640775523554411220393190899892347029736914971619184255688689282657270908851107869102896112967306700859958900257 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P03AtanShifted.hi) = N3.frac (7599779136821917460275179914375554153134075572562799158640775523554411220393190899892347029736914971619184255688689282657270908851107869102896112967306700859958900257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (3659869356097415690588942749110947338767047384084239835755023436630515914682309901060839412571956110789298233281028285858087361179427482572818619563701 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7599779136826358168081697644618798873650969051505285483351711530554527827176828527498724318532568534933054347308237036573964433139913626548387777524623761676592466399 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P03AtanShifted.lo) = N3.frac (7599779136826358168081697644618798873650969051505285483351711530554527827176828527498724318532568534933054347308237036573964433139913626548387777524623761676592466399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G014082P03AtanPositive.lo = N3.frac (7599779136821917460275179914375554153134075572562799158640775523554411220393190899892347029736914971619184255688689282657270908851107869102896112967306700859958900257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1bd45b56e9728449
  have hBridge46 : q11EdgeS000G014082P03AtanPositive.hi = N3.frac (7599779136826358168081697644618798873650969051505285483351711530554527827176828527498724318532568534933054347308237036573964433139913626548387777524623761676592466399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b2d35f6ad439ec3
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7599779136821917460275179914375554153134075572562799158640775523554411220393190899892347029736914971619184255688689282657270908851107869102896112967306700859958900257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7599779136821917460275179914375554153134075572562799158640775523554411220393190899892347029736914971619184255688689282657270908851107869102896112967306700859958900257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G014082P03AtanShifted.hi) = q11EdgeS000G014082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7599779136826358168081697644618798873650969051505285483351711530554527827176828527498724318532568534933054347308237036573964433139913626548387777524623761676592466399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7599779136826358168081697644618798873650969051505285483351711530554527827176828527498724318532568534933054347308237036573964433139913626548387777524623761676592466399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G014082P03AtanShifted.lo) = q11EdgeS000G014082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G014082P03AtanValue_exact : atanI q11EdgeS000G014082P03AtanArgument = q11EdgeS000G014082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G014082P03AtanArgument q11EdgeS000G014082P03AtanMagnitude q11EdgeS000G014082P03AtanPositive q11EdgeS000G014082P03AtanValue
    q11EdgeS000G014082P03AtanMagnitude_exact q11EdgeS000G014082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P03AtanArgument = N3.frac (742210046560908390197) (10612068962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10612068962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10612068962499999999 rfl
  have hInt7 : (0 : Int) * 10612068962500000000 ≤ (742210046560908390197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742210046560908390197 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G014082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G014082P03AtanPositive.lo = N3.frac (7599779136821917460275179914375554153134075572562799158640775523554411220393190899892347029736914971619184255688689282657270908851107869102896112967306700859958900257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1bd45b56e9728449
  have hBridge10 : q11EdgeS000G014082P03AtanPositive.hi = N3.frac (7599779136826358168081697644618798873650969051505285483351711530554527827176828527498724318532568534933054347308237036573964433139913626548387777524623761676592466399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1b2d35f6ad439ec3
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1711389154550 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7599779136821917460275179914375554153134075572562799158640775523554411220393190899892347029736914971619184255688689282657270908851107869102896112967306700859958900257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3874038854541101443398811497605197881321933414516525934278625469404885671260404987295738444915492469727133387045460704212184996120568201831085413165709442032894738432 rfl
  have hInt13 : (7599779136821917460275179914375554153134075572562799158640775523554411220393190899892347029736914971619184255688689282657270908851107869102896112967306700859958900257 : Int) * 1099511627776 < ((1711389154550 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1008570987437505155996467919618176293762983367995405506362024712759172313987384677923677819407250441415033422411614341910226603340318631905784065234290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS000G014082P03AtanPositive.lo) = N3.frac (1711389154550) 1099511627776 := root129_rdn_cert (1711389154550 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1711389154552 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7599779136826358168081697644618798873650969051505285483351711530554527827176828527498724318532568534933054347308237036573964433139913626548387777524623761676592466399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3874038881384394885958399163829556845089734599545536218905916233727959458023422724183018213600730793396173587496762048592784500632853058149663924598469607343075098623 rfl
  have hInt17 : (7599779136826358168081697644618798873650969051505285483351711530554527827176828527498724318532568534933054347308237036573964433139913626548387777524623761676592466399 : Int) * 1099511627776 ≤ (1711389154552 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1008570960594211713436880253393817329995182182966395221734733948436098527224366941036398050722012117745993221960312997529627098828033775587205553801530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS000G014082P03AtanPositive.hi) = N3.frac (1711389154552) 1099511627776 := root129_rup_cert (1711389154552 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G014082P03AtanValue.lo = N3.frac (855694577275) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G014082P03AtanValue.hi = N3.frac (213923644319) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711389154550 : Int) * 549755813888 = (855694577275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G014082P03AtanPositive.lo) = q11EdgeS000G014082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711389154552 : Int) * 137438953472 = (213923644319 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G014082P03AtanPositive.hi) = q11EdgeS000G014082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G014082P03 : EV := ⟨⟨((-784153425845 : Rat) / 1099511627776), ((-49009589115 : Rat) / 68719476736)⟩, ⟨((634774737829 : Rat) / 1099511627776), ((1269549475663 : Rat) / 2199023255552)⟩, ⟨((855694577275 : Rat) / 549755813888), ((213923644319 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G014082P03AtU_exact : edge q11EdgeS000G014082P03U q11EdgeS000G014082Y = q11EdgeS000G014082P03 := by
  refine q11Edge082_exact q11EdgeS000G014082P03U q11EdgeS000G014082Y q11EdgeS000G014082P03LogArgument q11EdgeS000G014082P03AtanArgument q11EdgeS000G014082P03LogValue q11EdgeS000G014082P03AtanValue q11EdgeS000G014082P03
    q11EdgeS000G014082P03LogArgument_exact q11EdgeS000G014082P03AtanArgument_exact q11EdgeS000G014082P03LogValue_exact q11EdgeS000G014082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G014082P03U = N3.frac (2226630139682725170591) (1250154618572335951250) := rfl
  have hBridge5 : q11EdgeS000G014082Y = N3.frac (25468965510000000) (1000123694857868761) := rfl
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
  have hInt17 : 0 < (1250154618572335951250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250154618572335951249 rfl
  have hInt18 : (0 : Int) * 1250154618572335951250 ≤ (2226630139682725170591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226630139682725170591 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G014082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000123694857868761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000123694857868760 rfl
  have hInt22 : (0 : Int) * 1000123694857868761 ≤ (25468965510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25468965510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G014082P03LogValue.lo = N3.frac (634774737829) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G014082P03LogValue.hi = N3.frac (1269549475663) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634774737829 : Int) * (1099511627776 : Int) = (634774737829 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.lo) = N3.frac (634774737829) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269549475663 : Int) * (2199023255552 : Int) = (1269549475663 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.hi) = N3.frac (1269549475663) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G014082P03AtanValue.lo = N3.frac (855694577275) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G014082P03AtanValue.hi = N3.frac (213923644319) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634774737829 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464736889947 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464736889947) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250154618572335951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374559539638153502961612881920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226630139682725170591 : Int) * (-464736889947 : Int) * (1374559539638153502961612881920000 : Int) = (-1034797166178403885101996367948677 : Int) * 1250154618572335951250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1034797166178403885101996367948677) (1374559539638153502961612881920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (25468965510000000 : Int) * (855694577275 : Int) * (4295498561369229696755040256 : Int) = (170262934966492224884765625 : Int) * 1000123694857868761 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G014082Y * q11EdgeS000G014082P03AtanValue.lo) = N3.frac (170262934966492224884765625) (4295498561369229696755040256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374559539638153502961612881920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295498561369229696755040256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374559539638153502961612881920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1034797166178403885101996367948677 : Int) * 4295498561369229696755040256 + (170262934966492224884765625 : Int) * 1374559539638153502961612881920000) * (1374559539638153502961612881920000 : Int) = (-980313026989126373138871367948677 : Int) * 1374559539638153502961612881920000 * 4295498561369229696755040256 := rfl
  have hBridge57 : ((q11EdgeS000G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P03AtanValue.lo)) = N3.frac (-980313026989126373138871367948677) (1374559539638153502961612881920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269549475663 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929473779889 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929473779889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250154618572335951250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749119079276307005923225763840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226630139682725170591 : Int) * (-929473779889 : Int) * (2749119079276307005923225763840000 : Int) = (-2069594332345674619505579110044399 : Int) * 1250154618572335951250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2069594332345674619505579110044399) (2749119079276307005923225763840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000123694857868761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073874640342307424188760064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (25468965510000000 : Int) * (213923644319 : Int) * (1073874640342307424188760064 : Int) = (42565733741672800294453125 : Int) * 1000123694857868761 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G014082Y * q11EdgeS000G014082P03AtanValue.hi) = N3.frac (42565733741672800294453125) (1073874640342307424188760064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749119079276307005923225763840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073874640342307424188760064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749119079276307005923225763840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2069594332345674619505579110044399 : Int) * 1073874640342307424188760064 + (42565733741672800294453125 : Int) * 2749119079276307005923225763840000) * (2749119079276307005923225763840000 : Int) = (-1960626053966992250751779110044399 : Int) * 2749119079276307005923225763840000 * 1073874640342307424188760064 := rfl
  have hBridge77 : ((q11EdgeS000G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P03AtanValue.hi)) = N3.frac (-1960626053966992250751779110044399) (2749119079276307005923225763840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374559539638153502961612881920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-784153425845 : Int) * 1374559539638153502961612881920000 ≤ (-980313026989126373138871367948677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351982235244474611521778926747648 rfl
  have hInt80 : (-980313026989126373138871367948677 : Int) * 1099511627776 < ((-784153425845 : Int)+1) * 1374559539638153502961612881920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022577304393678891439833955172351 rfl
  have hBridge81 : (rdn ((q11EdgeS000G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P03AtanValue.lo))) = N3.frac (-784153425845) 1099511627776 := root129_rdn_cert (-784153425845 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749119079276307005923225763840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-784153425840 : Int)-1) * 2749119079276307005923225763840000 < (-1960626053966992250751779110044399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2088533918700352731900243267813375 rfl
  have hInt84 : (-1960626053966992250751779110044399 : Int) * 1099511627776 ≤ (-784153425840 : Int) * 2749119079276307005923225763840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 660585160575954274022982496026624 rfl
  have hBridge85 : (rup ((q11EdgeS000G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P03AtanValue.hi))) = N3.frac (-784153425840) 1099511627776 := root129_rup_cert (-784153425840 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G014082P03.g.lo = N3.frac (-784153425845) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-784153425845 : Int) * 1099511627776 = (-784153425845 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P03AtanValue.lo))) = q11EdgeS000G014082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G014082P03.g.hi = N3.frac (-49009589115) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-784153425840 : Int) * 68719476736 = (-49009589115 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G014082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G014082Y * q11EdgeS000G014082P03AtanValue.hi))) = q11EdgeS000G014082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G014082P03.l.lo = N3.frac (634774737829) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634774737829 : Int) * 1099511627776 = (634774737829 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.lo) = q11EdgeS000G014082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G014082P03.l.hi = N3.frac (1269549475663) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269549475663 : Int) * 2199023255552 = (1269549475663 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G014082P03LogValue.hi) = q11EdgeS000G014082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G014082P03.a.lo = N3.frac (855694577275) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (855694577275 : Int) * 549755813888 = (855694577275 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G014082P03AtanValue.lo = q11EdgeS000G014082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G014082P03.a.hi = N3.frac (213923644319) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (213923644319 : Int) * 137438953472 = (213923644319 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G014082P03AtanValue.hi = q11EdgeS000G014082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G014082P03_exact : edge (q11EdgeS000G014082X - pinnedEdge 3) q11EdgeS000G014082Y = q11EdgeS000G014082P03 := by
  rw [q11EdgeS000G014082P03U_exact]
  exact q11EdgeS000G014082P03AtU_exact

end Li2Lean.P0.Q11Data
end
