/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G021.Coordinates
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
def q11EdgeS000G021082P03U : Rat := ((139155403267486100079 : Rat) / 78146248364956011250)
def q11EdgeS000G021082P03LogArgument : Rat := ((19372931614057448256154233034472803806241 : Rat) / 6106836133517390061659470147510126562500)
def q11EdgeS000G021082P03AtanArgument : Rat := ((139155403267486100079 : Rat) / 2950483946875000000)
theorem q11EdgeS000G021082P03U_exact : q11EdgeS000G021082X - pinnedEdge 3 = q11EdgeS000G021082P03U := by
  have hBridge1 : q11EdgeS000G021082X = N3.frac (751987233982334428441) (312584993459824045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312584993459824045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78146248364956011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751987233982334428441 : Int) * 32 - (20 : Int) * 312584993459824045000) * (78146248364956011250 : Int) = (139155403267486100079 : Int) * 312584993459824045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G021082X - pinnedEdge 3) = N3.frac (139155403267486100079) (78146248364956011250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G021082P03U = N3.frac (139155403267486100079) (78146248364956011250) := rfl
  have hInt9 : (78146248364956011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78146248364956011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (139155403267486100079 : Int) * 78146248364956011250 = (139155403267486100079 : Int) * 78146248364956011250 := rfl
  have hBridge12 : (q11EdgeS000G021082X - pinnedEdge 3) = q11EdgeS000G021082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G021082P03LogArgument_exact : q11EdgeS000G021082P03U ^ 2 + q11EdgeS000G021082Y ^ 2 = q11EdgeS000G021082P03LogArgument := by
  have hBridge1 : q11EdgeS000G021082P03U = N3.frac (139155403267486100079) (78146248364956011250) := rfl
  have hInt2 : (78146248364956011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78146248364956011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6106836133517390061659470147510126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139155403267486100079 : Int) * (139155403267486100079 : Int) * (6106836133517390061659470147510126562500 : Int) = (19364226258536681178331967409472803806241 : Int) * 78146248364956011250 * 78146248364956011250 := rfl
  have hBridge6 : (q11EdgeS000G021082P03U * q11EdgeS000G021082P03U) = N3.frac (19364226258536681178331967409472803806241) (6106836133517390061659470147510126562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03U ^ 2) = (q11EdgeS000G021082P03U * q11EdgeS000G021082P03U) := pow_two q11EdgeS000G021082P03U
  have hBridge8 : (q11EdgeS000G021082P03U ^ 2) = N3.frac (19364226258536681178331967409472803806241) (6106836133517390061659470147510126562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt10 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3908375125451129639462060894406481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2360387157500000 : Int) * (2360387157500000 : Int) * (3908375125451129639462060894406481 : Int) = (5571427533290929806250000000000 : Int) * 62516998691964809 * 62516998691964809 := rfl
  have hBridge14 : (q11EdgeS000G021082Y * q11EdgeS000G021082Y) = N3.frac (5571427533290929806250000000000) (3908375125451129639462060894406481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G021082Y ^ 2) = (q11EdgeS000G021082Y * q11EdgeS000G021082Y) := pow_two q11EdgeS000G021082Y
  have hBridge16 : (q11EdgeS000G021082Y ^ 2) = N3.frac (5571427533290929806250000000000) (3908375125451129639462060894406481) := hBridge15.trans hBridge14
  have hInt17 : (6106836133517390061659470147510126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3908375125451129639462060894406481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6106836133517390061659470147510126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19364226258536681178331967409472803806241 : Int) * 3908375125451129639462060894406481 + (5571427533290929806250000000000 : Int) * 6106836133517390061659470147510126562500) * (6106836133517390061659470147510126562500 : Int) = (19372931614057448256154233034472803806241 : Int) * 6106836133517390061659470147510126562500 * 3908375125451129639462060894406481 := rfl
  have hBridge21 : ((q11EdgeS000G021082P03U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = N3.frac (19372931614057448256154233034472803806241) (6106836133517390061659470147510126562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G021082P03LogArgument = N3.frac (19372931614057448256154233034472803806241) (6106836133517390061659470147510126562500) := rfl
  have hInt23 : (6106836133517390061659470147510126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6106836133517390061659470147510126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19372931614057448256154233034472803806241 : Int) * 6106836133517390061659470147510126562500 = (19372931614057448256154233034472803806241 : Int) * 6106836133517390061659470147510126562500 := rfl
  have hBridge26 : ((q11EdgeS000G021082P03U ^ 2) + (q11EdgeS000G021082Y ^ 2)) = q11EdgeS000G021082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G021082P03AtanArgument_exact : q11EdgeS000G021082P03U / q11EdgeS000G021082Y = q11EdgeS000G021082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G021082P03U = N3.frac (139155403267486100079) (78146248364956011250) := rfl
  have hBridge2 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
  have hInt3 : (78146248364956011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2950483946875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2360387157500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139155403267486100079 : Int) * 62516998691964809 * (2950483946875000000 : Int) = (139155403267486100079 : Int) * 78146248364956011250 * (2360387157500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G021082P03U / q11EdgeS000G021082Y) = N3.frac (139155403267486100079) (2950483946875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G021082P03AtanArgument = N3.frac (139155403267486100079) (2950483946875000000) := rfl
  have hInt10 : (2950483946875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2950483946875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (139155403267486100079 : Int) * 2950483946875000000 = (139155403267486100079 : Int) * 2950483946875000000 := rfl
  have hBridge13 : (q11EdgeS000G021082P03U / q11EdgeS000G021082Y) = q11EdgeS000G021082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G021082P03LogK : Int := 2
def q11EdgeS000G021082P03LogDown : Rat := ((872004877323 : Rat) / 1099511627776)
def q11EdgeS000G021082P03LogUp : Rat := ((218001219331 : Rat) / 274877906944)
def q11EdgeS000G021082P03LogY : Rat := ((-227506750453 : Rat) / 1971516505099)
theorem q11EdgeS000G021082P03LogK_exact : logRed q11EdgeS000G021082P03LogArgument = q11EdgeS000G021082P03LogK := by
  have hBridge1 : q11EdgeS000G021082P03LogArgument = N3.frac (19372931614057448256154233034472803806241) (6106836133517390061659470147510126562500) := rfl
  have hInt2 : (6106836133517390061659470147510126562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (853326928752381701907383560281629929861 : Int) * 19372931614057448256154233034472803806241 + (-2707039107275316841064347199777801493465 : Int) * 6106836133517390061659470147510126562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G021082P03LogArgument.num = (19372931614057448256154233034472803806241 : Int) ∧ q11EdgeS000G021082P03LogArgument.den = (6106836133517390061659470147510126562500 : Nat) := N3.canonical hInt2 (853326928752381701907383560281629929861) (-2707039107275316841064347199777801493465) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19372931614057448256154233034472803806241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19372931614057448256154233034472803806241 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19372931614057448256154233034472803806241 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6106836133517390061659470147510126562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6106836133517390061659470147510126562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6106836133517390061659470147510126562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6106836133517390061659470147510126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12213672267034780123318940295020253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19372931614057448256154233034472803806241 : Int) * 1 * (12213672267034780123318940295020253125000 : Int) = (19372931614057448256154233034472803806241 : Int) * 6106836133517390061659470147510126562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G021082P03LogArgument / pow2z (1 : Int)) = N3.frac (19372931614057448256154233034472803806241) (12213672267034780123318940295020253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12213672267034780123318940295020253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12213672267034780123318940295020253124999 rfl
  have hInt41 : (4 : Int) * 12213672267034780123318940295020253125000 < (19372931614057448256154233034472803806241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9264105774033224275186937923337398918722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G021082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G021082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G021082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19372931614057448256154233034472803806241 : Int) - (Nat.log2 6106836133517390061659470147510126562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G021082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G021082P03LogDown_exact : rdn (q11EdgeS000G021082P03LogArgument / pow2z q11EdgeS000G021082P03LogK) = q11EdgeS000G021082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G021082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P03LogArgument = N3.frac (19372931614057448256154233034472803806241) (6106836133517390061659470147510126562500) := rfl
  have hInt10 : (6106836133517390061659470147510126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19372931614057448256154233034472803806241 : Int) * 1 * (24427344534069560246637880590040506250000 : Int) = (19372931614057448256154233034472803806241 : Int) * 6106836133517390061659470147510126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P03LogArgument / pow2z q11EdgeS000G021082P03LogK) = N3.frac (19372931614057448256154233034472803806241) (24427344534069560246637880590040506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24427344534069560246637880590040506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872004877323 : Int) * 24427344534069560246637880590040506250000 ≤ (19372931614057448256154233034472803806241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7454459283010686323029926870665649000016 rfl
  have hInt18 : (19372931614057448256154233034472803806241 : Int) * 1099511627776 < ((872004877323 : Int)+1) * 24427344534069560246637880590040506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16972885251058873923607953719374857249983 rfl
  have hBridge19 : (rdn (q11EdgeS000G021082P03LogArgument / pow2z q11EdgeS000G021082P03LogK)) = N3.frac (872004877323) 1099511627776 := root129_rdn_cert (872004877323 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P03LogDown = N3.frac (872004877323) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872004877323 : Int) * 1099511627776 = (872004877323 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G021082P03LogArgument / pow2z q11EdgeS000G021082P03LogK)) = q11EdgeS000G021082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P03LogUp_exact : rup (q11EdgeS000G021082P03LogArgument / pow2z q11EdgeS000G021082P03LogK) = q11EdgeS000G021082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G021082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G021082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G021082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P03LogArgument = N3.frac (19372931614057448256154233034472803806241) (6106836133517390061659470147510126562500) := rfl
  have hInt10 : (6106836133517390061659470147510126562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24427344534069560246637880590040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19372931614057448256154233034472803806241 : Int) * 1 * (24427344534069560246637880590040506250000 : Int) = (19372931614057448256154233034472803806241 : Int) * 6106836133517390061659470147510126562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P03LogArgument / pow2z q11EdgeS000G021082P03LogK) = N3.frac (19372931614057448256154233034472803806241) (24427344534069560246637880590040506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24427344534069560246637880590040506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872004877324 : Int)-1) * 24427344534069560246637880590040506250000 < (19372931614057448256154233034472803806241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7454459283010686323029926870665649000015 rfl
  have hInt18 : (19372931614057448256154233034472803806241 : Int) * 1099511627776 ≤ (872004877324 : Int) * 24427344534069560246637880590040506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16972885251058873923607953719374857249984 rfl
  have hBridge19 : (rup (q11EdgeS000G021082P03LogArgument / pow2z q11EdgeS000G021082P03LogK)) = N3.frac (872004877324) 1099511627776 := root129_rup_cert (872004877324 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G021082P03LogUp = N3.frac (218001219331) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872004877324 : Int) * 274877906944 = (218001219331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G021082P03LogArgument / pow2z q11EdgeS000G021082P03LogK)) = q11EdgeS000G021082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G021082P03LogY_exact : logCoordinate q11EdgeS000G021082P03LogDown = q11EdgeS000G021082P03LogY := by
  have hBridge1 : q11EdgeS000G021082P03LogDown = N3.frac (872004877323) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((872004877323 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-227506750453 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G021082P03LogDown - (1 : Rat)) = N3.frac (-227506750453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((872004877323 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1971516505099 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G021082P03LogDown + (1 : Rat)) = N3.frac (1971516505099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-227506750453 : Int) * 1099511627776 * (1971516505099 : Int) = (-227506750453 : Int) * 1099511627776 * (1971516505099 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G021082P03LogDown - (1 : Rat)) / (q11EdgeS000G021082P03LogDown + (1 : Rat))) = N3.frac (-227506750453) (1971516505099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G021082P03LogDown = ((q11EdgeS000G021082P03LogDown - (1 : Rat)) / (q11EdgeS000G021082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G021082P03LogDown = N3.frac (-227506750453) (1971516505099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt23 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-227506750453 : Int) * 1971516505099 = (-227506750453 : Int) * 1971516505099 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G021082P03LogDown = q11EdgeS000G021082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G021082P03LogH0 : Rat := ((3087780195517537469158926869189811761317312760084565768016581894688511924013875925130113157884976882312148725433669443536432268 : Rat) / 3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465)
def q11EdgeS000G021082P03LogH1 : Rat := ((265750793061972510325564328159814313124862066971917716102356672868172521875057952589139490466667467267 : Rat) / 790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465)
def q11EdgeS000G021082P03LogH2 : Rat := ((41085629979911496200656637798118808048920411357315097787416725319614605635168 : Rat) / 203472509953664668041507119721039849538703054524682563556912835990249428724465)
def q11EdgeS000G021082P03LogH3 : Rat := ((1511333525366402139021992619334529531547255569224895 : Rat) / 10469716056619824321982670046303993534642336525443493)
def q11EdgeS000G021082P03LogH4 : Rat := ((43221484522170680764344692 : Rat) / 384800855657899754006980299)
def q11EdgeS000G021082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P03LogP1 : Rat := ((51759321501683615705209 : Rat) / 3886877329877775292999801)
def q11EdgeS000G021082P03LogP2 : Rat := ((2679027362314647863139558273229826398389733681 : Rat) / 15107815377517784014405007281823944494433386039601)
def q11EdgeS000G021082P03LogP3 : Rat := ((138664638557851295449405979044737640262409892372115017553362514444329 : Rat) / 58722225094852718049497004248496349073218774754598142440667485134271119401)
def q11EdgeS000G021082P03LogP4 : Rat := ((7177187608030579513590418954930644265482965022439482611282530006297382406318914418105809761 : Rat) / 228246085481162822718853617321846887267918494364134496047995992637779406788161243273109039540239201)
def q11EdgeS000G021082P03LogP5 : Rat := ((371486360881954372651351814007359708147655456802415708744262727955462770153598393588709396913231692278746010745049 : Rat) / 887164535290076606742843587759666401697964119666656721755826409846194246883711752535010787277267055719944830248992385399001)
def q11EdgeS000G021082P03LogP6 : Rat := ((19227881986379540193843922633128701367587830579214744010549011976366086642220214206157643681573891280228918050374535169336221163640260241 : Rat) / 3448299720090550311325286561989691818016994405646493028048131517500461131814779940836896735692283683878142628752715651072563891175486475197598598801)
theorem q11EdgeS000G021082P03LogH6_exact : hsum (q11EdgeS000G021082P03LogY ^ 2) 6 0 = q11EdgeS000G021082P03LogH6 := by
  have hBridge1 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt2 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge6 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge8 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G021082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G021082P03LogH5_exact : hsum (q11EdgeS000G021082P03LogY ^ 2) 5 1 = q11EdgeS000G021082P03LogH5 := by
  have hBridge1 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt2 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge6 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge8 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51759321501683615705209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3886877329877775292999801 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH6)) = q11EdgeS000G021082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P03LogY ^ 2) 5 0 q11EdgeS000G021082P03LogH6 q11EdgeS000G021082P03LogH5 q11EdgeS000G021082P03LogH6_exact hBridge32
theorem q11EdgeS000G021082P03LogH4_exact : hsum (q11EdgeS000G021082P03LogY ^ 2) 4 2 = q11EdgeS000G021082P03LogH4 := by
  have hBridge1 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt2 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge6 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge8 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P03LogH4 = N3.frac (43221484522170680764344692) (384800855657899754006980299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42755650628655528222997811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51759321501683615705209 : Int) * (1 : Int) * (42755650628655528222997811 : Int) = (51759321501683615705209 : Int) * 3886877329877775292999801 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH5) = N3.frac (51759321501683615705209) (42755650628655528222997811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42755650628655528222997811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384800855657899754006980299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42755650628655528222997811 + (51759321501683615705209 : Int) * 9) * (384800855657899754006980299 : Int) = (43221484522170680764344692 : Int) * 9 * 42755650628655528222997811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH5)) = N3.frac (43221484522170680764344692) (384800855657899754006980299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384800855657899754006980299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384800855657899754006980299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43221484522170680764344692 : Int) * 384800855657899754006980299 = (43221484522170680764344692 : Int) * 384800855657899754006980299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH5)) = q11EdgeS000G021082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P03LogY ^ 2) 4 1 q11EdgeS000G021082P03LogH5 q11EdgeS000G021082P03LogH4 q11EdgeS000G021082P03LogH5_exact hBridge32
theorem q11EdgeS000G021082P03LogH3_exact : hsum (q11EdgeS000G021082P03LogY ^ 2) 3 3 = q11EdgeS000G021082P03LogH3 := by
  have hBridge1 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt2 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge6 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge8 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P03LogH3 = N3.frac (1511333525366402139021992619334529531547255569224895) (10469716056619824321982670046303993534642336525443493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P03LogH4 = N3.frac (43221484522170680764344692) (384800855657899754006980299) := rfl
  have hInt19 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384800855657899754006980299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1495673722374260617426095720900570504948905217920499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51759321501683615705209 : Int) * (43221484522170680764344692 : Int) * (1495673722374260617426095720900570504948905217920499 : Int) = (2237114713163074513699556919137003799764335900628 : Int) * 3886877329877775292999801 * 384800855657899754006980299 := rfl
  have hBridge23 : ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH4) = N3.frac (2237114713163074513699556919137003799764335900628) (1495673722374260617426095720900570504948905217920499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1495673722374260617426095720900570504948905217920499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10469716056619824321982670046303993534642336525443493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1495673722374260617426095720900570504948905217920499 + (2237114713163074513699556919137003799764335900628 : Int) * 7) * (10469716056619824321982670046303993534642336525443493 : Int) = (1511333525366402139021992619334529531547255569224895 : Int) * 7 * 1495673722374260617426095720900570504948905217920499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH4)) = N3.frac (1511333525366402139021992619334529531547255569224895) (10469716056619824321982670046303993534642336525443493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10469716056619824321982670046303993534642336525443493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10469716056619824321982670046303993534642336525443493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1511333525366402139021992619334529531547255569224895 : Int) * 10469716056619824321982670046303993534642336525443493 = (1511333525366402139021992619334529531547255569224895 : Int) * 10469716056619824321982670046303993534642336525443493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH4)) = q11EdgeS000G021082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P03LogY ^ 2) 3 2 q11EdgeS000G021082P03LogH4 q11EdgeS000G021082P03LogH3 q11EdgeS000G021082P03LogH4_exact hBridge32
theorem q11EdgeS000G021082P03LogH2_exact : hsum (q11EdgeS000G021082P03LogY ^ 2) 2 4 = q11EdgeS000G021082P03LogH2 := by
  have hBridge1 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt2 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge6 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge8 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P03LogH2 = N3.frac (41085629979911496200656637798118808048920411357315097787416725319614605635168) (203472509953664668041507119721039849538703054524682563556912835990249428724465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P03LogH3 = N3.frac (1511333525366402139021992619334529531547255569224895) (10469716056619824321982670046303993534642336525443493) := rfl
  have hInt19 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10469716056619824321982670046303993534642336525443493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40694501990732933608301423944207969907740610904936512711382567198049885744893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51759321501683615705209 : Int) * (1511333525366402139021992619334529531547255569224895 : Int) * (40694501990732933608301423944207969907740610904936512711382567198049885744893 : Int) = (78225597835712518471042770782167628235960090475717015206831624312943978055 : Int) * 3886877329877775292999801 * 10469716056619824321982670046303993534642336525443493 := rfl
  have hBridge23 : ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH3) = N3.frac (78225597835712518471042770782167628235960090475717015206831624312943978055) (40694501990732933608301423944207969907740610904936512711382567198049885744893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40694501990732933608301423944207969907740610904936512711382567198049885744893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (203472509953664668041507119721039849538703054524682563556912835990249428724465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40694501990732933608301423944207969907740610904936512711382567198049885744893 + (78225597835712518471042770782167628235960090475717015206831624312943978055 : Int) * 5) * (203472509953664668041507119721039849538703054524682563556912835990249428724465 : Int) = (41085629979911496200656637798118808048920411357315097787416725319614605635168 : Int) * 5 * 40694501990732933608301423944207969907740610904936512711382567198049885744893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH3)) = N3.frac (41085629979911496200656637798118808048920411357315097787416725319614605635168) (203472509953664668041507119721039849538703054524682563556912835990249428724465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (203472509953664668041507119721039849538703054524682563556912835990249428724465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (203472509953664668041507119721039849538703054524682563556912835990249428724465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41085629979911496200656637798118808048920411357315097787416725319614605635168 : Int) * 203472509953664668041507119721039849538703054524682563556912835990249428724465 = (41085629979911496200656637798118808048920411357315097787416725319614605635168 : Int) * 203472509953664668041507119721039849538703054524682563556912835990249428724465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH3)) = q11EdgeS000G021082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P03LogY ^ 2) 2 3 q11EdgeS000G021082P03LogH3 q11EdgeS000G021082P03LogH2 q11EdgeS000G021082P03LogH3_exact hBridge32
theorem q11EdgeS000G021082P03LogH1_exact : hsum (q11EdgeS000G021082P03LogY ^ 2) 1 5 = q11EdgeS000G021082P03LogH1 := by
  have hBridge1 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt2 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge6 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge8 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P03LogH1 = N3.frac (265750793061972510325564328159814313124862066971917716102356672868172521875057952589139490466667467267) (790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P03LogH2 = N3.frac (41085629979911496200656637798118808048920411357315097787416725319614605635168) (203472509953664668041507119721039849538703054524682563556912835990249428724465) := rfl
  have hInt19 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (203472509953664668041507119721039849538703054524682563556912835990249428724465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51759321501683615705209 : Int) * (41085629979911496200656637798118808048920411357315097787416725319614605635168 : Int) * (790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465 : Int) = (2126564331229450085288400153081158330416205981342373166921301371537307034731716608698549797691190112 : Int) * 3886877329877775292999801 * 203472509953664668041507119721039849538703054524682563556912835990249428724465 := rfl
  have hBridge23 : ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH2) = N3.frac (2126564331229450085288400153081158330416205981342373166921301371537307034731716608698549797691190112) (790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465 + (2126564331229450085288400153081158330416205981342373166921301371537307034731716608698549797691190112 : Int) * 3) * (790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465 : Int) = (265750793061972510325564328159814313124862066971917716102356672868172521875057952589139490466667467267 : Int) * 3 * 790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH2)) = N3.frac (265750793061972510325564328159814313124862066971917716102356672868172521875057952589139490466667467267) (790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (265750793061972510325564328159814313124862066971917716102356672868172521875057952589139490466667467267 : Int) * 790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465 = (265750793061972510325564328159814313124862066971917716102356672868172521875057952589139490466667467267 : Int) * 790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH2)) = q11EdgeS000G021082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P03LogY ^ 2) 1 4 q11EdgeS000G021082P03LogH2 q11EdgeS000G021082P03LogH1 q11EdgeS000G021082P03LogH2_exact hBridge32
theorem q11EdgeS000G021082P03LogH0_exact : hsum (q11EdgeS000G021082P03LogY ^ 2) 0 6 = q11EdgeS000G021082P03LogH0 := by
  have hBridge1 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt2 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge6 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge8 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G021082P03LogH0 = N3.frac (3087780195517537469158926869189811761317312760084565768016581894688511924013875925130113157884976882312148725433669443536432268) (3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G021082P03LogH1 = N3.frac (265750793061972510325564328159814313124862066971917716102356672868172521875057952589139490466667467267) (790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465) := rfl
  have hInt19 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (51759321501683615705209 : Int) * (265750793061972510325564328159814313124862066971917716102356672868172521875057952589139490466667467267 : Int) * (3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465 : Int) = (13755080737422026794973837602567679433867085439600227132643384571448858561814702596300779969246534242539888620910828128893803 : Int) * 3886877329877775292999801 * 790872686192229180720827784020199464383337582971726028806306114489905644520978707941322822006928831465 := rfl
  have hBridge23 : ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH1) = N3.frac (13755080737422026794973837602567679433867085439600227132643384571448858561814702596300779969246534242539888620910828128893803) (3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465 + (13755080737422026794973837602567679433867085439600227132643384571448858561814702596300779969246534242539888620910828128893803 : Int) * 1) * (3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465 : Int) = (3087780195517537469158926869189811761317312760084565768016581894688511924013875925130113157884976882312148725433669443536432268 : Int) * 1 * 3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH1)) = N3.frac (3087780195517537469158926869189811761317312760084565768016581894688511924013875925130113157884976882312148725433669443536432268) (3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3087780195517537469158926869189811761317312760084565768016581894688511924013875925130113157884976882312148725433669443536432268 : Int) * 3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465 = (3087780195517537469158926869189811761317312760084565768016581894688511924013875925130113157884976882312148725433669443536432268 : Int) * 3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G021082P03LogY ^ 2) * q11EdgeS000G021082P03LogH1)) = q11EdgeS000G021082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G021082P03LogY ^ 2) 0 5 q11EdgeS000G021082P03LogH1 q11EdgeS000G021082P03LogH0 q11EdgeS000G021082P03LogH1_exact hBridge32
theorem q11EdgeS000G021082P03LogP0_exact : (q11EdgeS000G021082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P03LogP0 := by
  have hBridge1 : q11EdgeS000G021082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G021082P03LogP1_exact : (q11EdgeS000G021082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P03LogP1 := by
  have hBridge1 : q11EdgeS000G021082P03LogP1 = N3.frac (51759321501683615705209) (3886877329877775292999801) := rfl
  have hBridge2 : q11EdgeS000G021082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt4 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge8 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge10 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (51759321501683615705209 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1 * 3886877329877775292999801 := rfl
  have hBridge15 : (q11EdgeS000G021082P03LogP0 * (q11EdgeS000G021082P03LogY ^ 2)) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51759321501683615705209 : Int) * 3886877329877775292999801 = (51759321501683615705209 : Int) * 3886877329877775292999801 := rfl
  have hBridge19 : (q11EdgeS000G021082P03LogP0 * (q11EdgeS000G021082P03LogY ^ 2)) = q11EdgeS000G021082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P03LogY ^ 2) 0 q11EdgeS000G021082P03LogP0 q11EdgeS000G021082P03LogP1 q11EdgeS000G021082P03LogP0_exact hBridge19
theorem q11EdgeS000G021082P03LogP2_exact : (q11EdgeS000G021082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P03LogP2 := by
  have hBridge1 : q11EdgeS000G021082P03LogP2 = N3.frac (2679027362314647863139558273229826398389733681) (15107815377517784014405007281823944494433386039601) := rfl
  have hBridge2 : q11EdgeS000G021082P03LogP1 = N3.frac (51759321501683615705209) (3886877329877775292999801) := rfl
  have hBridge3 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt4 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge8 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge10 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge9.trans hBridge8
  have hInt11 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15107815377517784014405007281823944494433386039601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51759321501683615705209 : Int) * (51759321501683615705209 : Int) * (15107815377517784014405007281823944494433386039601 : Int) = (2679027362314647863139558273229826398389733681 : Int) * 3886877329877775292999801 * 3886877329877775292999801 := rfl
  have hBridge15 : (q11EdgeS000G021082P03LogP1 * (q11EdgeS000G021082P03LogY ^ 2)) = N3.frac (2679027362314647863139558273229826398389733681) (15107815377517784014405007281823944494433386039601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15107815377517784014405007281823944494433386039601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15107815377517784014405007281823944494433386039601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2679027362314647863139558273229826398389733681 : Int) * 15107815377517784014405007281823944494433386039601 = (2679027362314647863139558273229826398389733681 : Int) * 15107815377517784014405007281823944494433386039601 := rfl
  have hBridge19 : (q11EdgeS000G021082P03LogP1 * (q11EdgeS000G021082P03LogY ^ 2)) = q11EdgeS000G021082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P03LogY ^ 2) 1 q11EdgeS000G021082P03LogP1 q11EdgeS000G021082P03LogP2 q11EdgeS000G021082P03LogP1_exact hBridge19
theorem q11EdgeS000G021082P03LogP3_exact : (q11EdgeS000G021082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P03LogP3 := by
  have hBridge1 : q11EdgeS000G021082P03LogP3 = N3.frac (138664638557851295449405979044737640262409892372115017553362514444329) (58722225094852718049497004248496349073218774754598142440667485134271119401) := rfl
  have hBridge2 : q11EdgeS000G021082P03LogP2 = N3.frac (2679027362314647863139558273229826398389733681) (15107815377517784014405007281823944494433386039601) := rfl
  have hBridge3 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt4 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge8 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge10 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge9.trans hBridge8
  have hInt11 : (15107815377517784014405007281823944494433386039601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58722225094852718049497004248496349073218774754598142440667485134271119401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2679027362314647863139558273229826398389733681 : Int) * (51759321501683615705209 : Int) * (58722225094852718049497004248496349073218774754598142440667485134271119401 : Int) = (138664638557851295449405979044737640262409892372115017553362514444329 : Int) * 15107815377517784014405007281823944494433386039601 * 3886877329877775292999801 := rfl
  have hBridge15 : (q11EdgeS000G021082P03LogP2 * (q11EdgeS000G021082P03LogY ^ 2)) = N3.frac (138664638557851295449405979044737640262409892372115017553362514444329) (58722225094852718049497004248496349073218774754598142440667485134271119401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58722225094852718049497004248496349073218774754598142440667485134271119401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58722225094852718049497004248496349073218774754598142440667485134271119401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138664638557851295449405979044737640262409892372115017553362514444329 : Int) * 58722225094852718049497004248496349073218774754598142440667485134271119401 = (138664638557851295449405979044737640262409892372115017553362514444329 : Int) * 58722225094852718049497004248496349073218774754598142440667485134271119401 := rfl
  have hBridge19 : (q11EdgeS000G021082P03LogP2 * (q11EdgeS000G021082P03LogY ^ 2)) = q11EdgeS000G021082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P03LogY ^ 2) 2 q11EdgeS000G021082P03LogP2 q11EdgeS000G021082P03LogP3 q11EdgeS000G021082P03LogP2_exact hBridge19
theorem q11EdgeS000G021082P03LogP4_exact : (q11EdgeS000G021082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P03LogP4 := by
  have hBridge1 : q11EdgeS000G021082P03LogP4 = N3.frac (7177187608030579513590418954930644265482965022439482611282530006297382406318914418105809761) (228246085481162822718853617321846887267918494364134496047995992637779406788161243273109039540239201) := rfl
  have hBridge2 : q11EdgeS000G021082P03LogP3 = N3.frac (138664638557851295449405979044737640262409892372115017553362514444329) (58722225094852718049497004248496349073218774754598142440667485134271119401) := rfl
  have hBridge3 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt4 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge8 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge10 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge9.trans hBridge8
  have hInt11 : (58722225094852718049497004248496349073218774754598142440667485134271119401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (228246085481162822718853617321846887267918494364134496047995992637779406788161243273109039540239201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (138664638557851295449405979044737640262409892372115017553362514444329 : Int) * (51759321501683615705209 : Int) * (228246085481162822718853617321846887267918494364134496047995992637779406788161243273109039540239201 : Int) = (7177187608030579513590418954930644265482965022439482611282530006297382406318914418105809761 : Int) * 58722225094852718049497004248496349073218774754598142440667485134271119401 * 3886877329877775292999801 := rfl
  have hBridge15 : (q11EdgeS000G021082P03LogP3 * (q11EdgeS000G021082P03LogY ^ 2)) = N3.frac (7177187608030579513590418954930644265482965022439482611282530006297382406318914418105809761) (228246085481162822718853617321846887267918494364134496047995992637779406788161243273109039540239201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (228246085481162822718853617321846887267918494364134496047995992637779406788161243273109039540239201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (228246085481162822718853617321846887267918494364134496047995992637779406788161243273109039540239201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7177187608030579513590418954930644265482965022439482611282530006297382406318914418105809761 : Int) * 228246085481162822718853617321846887267918494364134496047995992637779406788161243273109039540239201 = (7177187608030579513590418954930644265482965022439482611282530006297382406318914418105809761 : Int) * 228246085481162822718853617321846887267918494364134496047995992637779406788161243273109039540239201 := rfl
  have hBridge19 : (q11EdgeS000G021082P03LogP3 * (q11EdgeS000G021082P03LogY ^ 2)) = q11EdgeS000G021082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P03LogY ^ 2) 3 q11EdgeS000G021082P03LogP3 q11EdgeS000G021082P03LogP4 q11EdgeS000G021082P03LogP3_exact hBridge19
theorem q11EdgeS000G021082P03LogP5_exact : (q11EdgeS000G021082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P03LogP5 := by
  have hBridge1 : q11EdgeS000G021082P03LogP5 = N3.frac (371486360881954372651351814007359708147655456802415708744262727955462770153598393588709396913231692278746010745049) (887164535290076606742843587759666401697964119666656721755826409846194246883711752535010787277267055719944830248992385399001) := rfl
  have hBridge2 : q11EdgeS000G021082P03LogP4 = N3.frac (7177187608030579513590418954930644265482965022439482611282530006297382406318914418105809761) (228246085481162822718853617321846887267918494364134496047995992637779406788161243273109039540239201) := rfl
  have hBridge3 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt4 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge8 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge10 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge9.trans hBridge8
  have hInt11 : (228246085481162822718853617321846887267918494364134496047995992637779406788161243273109039540239201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (887164535290076606742843587759666401697964119666656721755826409846194246883711752535010787277267055719944830248992385399001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7177187608030579513590418954930644265482965022439482611282530006297382406318914418105809761 : Int) * (51759321501683615705209 : Int) * (887164535290076606742843587759666401697964119666656721755826409846194246883711752535010787277267055719944830248992385399001 : Int) = (371486360881954372651351814007359708147655456802415708744262727955462770153598393588709396913231692278746010745049 : Int) * 228246085481162822718853617321846887267918494364134496047995992637779406788161243273109039540239201 * 3886877329877775292999801 := rfl
  have hBridge15 : (q11EdgeS000G021082P03LogP4 * (q11EdgeS000G021082P03LogY ^ 2)) = N3.frac (371486360881954372651351814007359708147655456802415708744262727955462770153598393588709396913231692278746010745049) (887164535290076606742843587759666401697964119666656721755826409846194246883711752535010787277267055719944830248992385399001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (887164535290076606742843587759666401697964119666656721755826409846194246883711752535010787277267055719944830248992385399001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (887164535290076606742843587759666401697964119666656721755826409846194246883711752535010787277267055719944830248992385399001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (371486360881954372651351814007359708147655456802415708744262727955462770153598393588709396913231692278746010745049 : Int) * 887164535290076606742843587759666401697964119666656721755826409846194246883711752535010787277267055719944830248992385399001 = (371486360881954372651351814007359708147655456802415708744262727955462770153598393588709396913231692278746010745049 : Int) * 887164535290076606742843587759666401697964119666656721755826409846194246883711752535010787277267055719944830248992385399001 := rfl
  have hBridge19 : (q11EdgeS000G021082P03LogP4 * (q11EdgeS000G021082P03LogY ^ 2)) = q11EdgeS000G021082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P03LogY ^ 2) 4 q11EdgeS000G021082P03LogP4 q11EdgeS000G021082P03LogP5 q11EdgeS000G021082P03LogP4_exact hBridge19
theorem q11EdgeS000G021082P03LogP6_exact : (q11EdgeS000G021082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P03LogP6 := by
  have hBridge1 : q11EdgeS000G021082P03LogP6 = N3.frac (19227881986379540193843922633128701367587830579214744010549011976366086642220214206157643681573891280228918050374535169336221163640260241) (3448299720090550311325286561989691818016994405646493028048131517500461131814779940836896735692283683878142628752715651072563891175486475197598598801) := rfl
  have hBridge2 : q11EdgeS000G021082P03LogP5 = N3.frac (371486360881954372651351814007359708147655456802415708744262727955462770153598393588709396913231692278746010745049) (887164535290076606742843587759666401697964119666656721755826409846194246883711752535010787277267055719944830248992385399001) := rfl
  have hBridge3 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hInt4 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge8 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge10 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge9.trans hBridge8
  have hInt11 : (887164535290076606742843587759666401697964119666656721755826409846194246883711752535010787277267055719944830248992385399001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3448299720090550311325286561989691818016994405646493028048131517500461131814779940836896735692283683878142628752715651072563891175486475197598598801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (371486360881954372651351814007359708147655456802415708744262727955462770153598393588709396913231692278746010745049 : Int) * (51759321501683615705209 : Int) * (3448299720090550311325286561989691818016994405646493028048131517500461131814779940836896735692283683878142628752715651072563891175486475197598598801 : Int) = (19227881986379540193843922633128701367587830579214744010549011976366086642220214206157643681573891280228918050374535169336221163640260241 : Int) * 887164535290076606742843587759666401697964119666656721755826409846194246883711752535010787277267055719944830248992385399001 * 3886877329877775292999801 := rfl
  have hBridge15 : (q11EdgeS000G021082P03LogP5 * (q11EdgeS000G021082P03LogY ^ 2)) = N3.frac (19227881986379540193843922633128701367587830579214744010549011976366086642220214206157643681573891280228918050374535169336221163640260241) (3448299720090550311325286561989691818016994405646493028048131517500461131814779940836896735692283683878142628752715651072563891175486475197598598801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3448299720090550311325286561989691818016994405646493028048131517500461131814779940836896735692283683878142628752715651072563891175486475197598598801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3448299720090550311325286561989691818016994405646493028048131517500461131814779940836896735692283683878142628752715651072563891175486475197598598801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19227881986379540193843922633128701367587830579214744010549011976366086642220214206157643681573891280228918050374535169336221163640260241 : Int) * 3448299720090550311325286561989691818016994405646493028048131517500461131814779940836896735692283683878142628752715651072563891175486475197598598801 = (19227881986379540193843922633128701367587830579214744010549011976366086642220214206157643681573891280228918050374535169336221163640260241 : Int) * 3448299720090550311325286561989691818016994405646493028048131517500461131814779940836896735692283683878142628752715651072563891175486475197598598801 := rfl
  have hBridge19 : (q11EdgeS000G021082P03LogP5 * (q11EdgeS000G021082P03LogY ^ 2)) = q11EdgeS000G021082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P03LogY ^ 2) 5 q11EdgeS000G021082P03LogP5 q11EdgeS000G021082P03LogP6 q11EdgeS000G021082P03LogP5_exact hBridge19
def q11EdgeS000G021082P03LogPositive : QI := ⟨((1269350982001 : Rat) / 1099511627776), ((634675491003 : Rat) / 549755813888)⟩
theorem q11EdgeS000G021082P03LogPositive_exact : logPos q11EdgeS000G021082P03LogArgument q11EdgeS000G021082P03LogK = q11EdgeS000G021082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G021082P03LogArgument q11EdgeS000G021082P03LogK q11EdgeS000G021082P03LogDown q11EdgeS000G021082P03LogUp q11EdgeS000G021082P03LogY q11EdgeS000G021082P03LogH0 q11EdgeS000G021082P03LogP6 q11EdgeS000G021082P03LogPositive
    q11EdgeS000G021082P03LogDown_exact q11EdgeS000G021082P03LogUp_exact q11EdgeS000G021082P03LogY_exact q11EdgeS000G021082P03LogH0_exact q11EdgeS000G021082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P03LogDown = N3.frac (872004877323) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G021082P03LogUp = N3.frac (218001219331) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G021082P03LogY = N3.frac (-227506750453) (1971516505099) := rfl
  have hBridge7 : q11EdgeS000G021082P03LogH0 = N3.frac (3087780195517537469158926869189811761317312760084565768016581894688511924013875925130113157884976882312148725433669443536432268) (3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465) := rfl
  have hBridge8 : q11EdgeS000G021082P03LogP6 = N3.frac (19227881986379540193843922633128701367587830579214744010549011976366086642220214206157643681573891280228918050374535169336221163640260241) (3448299720090550311325286561989691818016994405646493028048131517500461131814779940836896735692283683878142628752715651072563891175486475197598598801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (872004877323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872004877322 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G021082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1971516505099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1971516505098 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-227506750453 : Int) * 1 < (0 : Int) * 1971516505099 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227506750452 rfl
  have hBridge16 : q11EdgeS000G021082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G021082P03LogY) = N3.frac (227506750453) (1971516505099) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-227506750453) (1971516505099))
  have hInt18 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-227506750453 : Int) * (3087780195517537469158926869189811761317312760084565768016581894688511924013875925130113157884976882312148725433669443536432268 : Int) * (6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035 : Int) = (-702490838395323946181017159026043078672062272657111963361014785880937208462539768207881165766589224841863969727459848294734469809812817404 : Int) * 1971516505099 * 3074025114780115442363953031587244081883445674644965540883938510117063065452061222533812377915730348069608836812758615407538465 := rfl
  have hBridge22 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogH0) = N3.frac (-702490838395323946181017159026043078672062272657111963361014785880937208462539768207881165766589224841863969727459848294734469809812817404) (6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-702490838395323946181017159026043078672062272657111963361014785880937208462539768207881165766589224841863969727459848294734469809812817404 : Int) * (6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035 : Int) = (-1404981676790647892362034318052086157344124545314223926722029571761874416925079536415762331533178449683727939454919696589468939619625634808 : Int) * 1 * 6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogH0)) = N3.frac (-1404981676790647892362034318052086157344124545314223926722029571761874416925079536415762331533178449683727939454919696589468939619625634808) (6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3448299720090550311325286561989691818016994405646493028048131517500461131814779940836896735692283683878142628752715651072563891175486475197598598801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6798379812686781705599655361638586428720940331208408646323322030939620486716364908352528641540812660741496686034002589907899513575679262482711934945606971786299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (227506750453 : Int) * (19227881986379540193843922633128701367587830579214744010549011976366086642220214206157643681573891280228918050374535169336221163640260241 : Int) * (6798379812686781705599655361638586428720940331208408646323322030939620486716364908352528641540812660741496686034002589907899513575679262482711934945606971786299 : Int) = (4374472948814983995825732553325850132667764394145051214306250467232827607483770967272512537042323477771193151600746655956047765930321963713164639173 : Int) * 1971516505099 * 3448299720090550311325286561989691818016994405646493028048131517500461131814779940836896735692283683878142628752715651072563891175486475197598598801 := rfl
  have hBridge32 : ((-q11EdgeS000G021082P03LogY) * q11EdgeS000G021082P03LogP6) = N3.frac (4374472948814983995825732553325850132667764394145051214306250467232827607483770967272512537042323477771193151600746655956047765930321963713164639173) (6798379812686781705599655361638586428720940331208408646323322030939620486716364908352528641540812660741496686034002589907899513575679262482711934945606971786299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1971516505099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-227506750453 : Int) * (-227506750453 : Int) * (3886877329877775292999801 : Int) = (51759321501683615705209 : Int) * 1971516505099 * 1971516505099 := rfl
  have hBridge37 : (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) = N3.frac (51759321501683615705209) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G021082P03LogY ^ 2) = (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogY) := pow_two q11EdgeS000G021082P03LogY
  have hBridge39 : (q11EdgeS000G021082P03LogY ^ 2) = N3.frac (51759321501683615705209) (3886877329877775292999801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3886877329877775292999801 - (51759321501683615705209 : Int) * 1) * (3886877329877775292999801 : Int) = (3835118008376091677294592 : Int) * 1 * 3886877329877775292999801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G021082P03LogY ^ 2)) = N3.frac (3835118008376091677294592) (3886877329877775292999801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6798379812686781705599655361638586428720940331208408646323322030939620486716364908352528641540812660741496686034002589907899513575679262482711934945606971786299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3886877329877775292999801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6707849678455229872381855738946190661695610654318673518641813167680525010151315335296577459174972143264244009323862077077868028780463568041035904469018091716608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3835118008376091677294592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4374472948814983995825732553325850132667764394145051214306250467232827607483770967272512537042323477771193151600746655956047765930321963713164639173 : Int) * 3886877329877775292999801 * (6707849678455229872381855738946190661695610654318673518641813167680525010151315335296577459174972143264244009323862077077868028780463568041035904469018091716608 : Int) = (4374472948814983995825732553325850132667764394145051214306250467232827607483770967272512537042323477771193151600746655956047765930321963713164639173 : Int) * 6798379812686781705599655361638586428720940331208408646323322030939620486716364908352528641540812660741496686034002589907899513575679262482711934945606971786299 * (3835118008376091677294592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G021082P03LogY) * q11EdgeS000G021082P03LogP6) / ((1 : Rat) - (q11EdgeS000G021082P03LogY ^ 2))) = N3.frac (4374472948814983995825732553325850132667764394145051214306250467232827607483770967272512537042323477771193151600746655956047765930321963713164639173) (6707849678455229872381855738946190661695610654318673518641813167680525010151315335296577459174972143264244009323862077077868028780463568041035904469018091716608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6707849678455229872381855738946190661695610654318673518641813167680525010151315335296577459174972143264244009323862077077868028780463568041035904469018091716608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3353924839227614936190927869473095330847805327159336759320906583840262505075657667648288729587486071632122004661931038538934014390231784020517952234509045858304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4374472948814983995825732553325850132667764394145051214306250467232827607483770967272512537042323477771193151600746655956047765930321963713164639173 : Int) * (3353924839227614936190927869473095330847805327159336759320906583840262505075657667648288729587486071632122004661931038538934014390231784020517952234509045858304 : Int) = (4374472948814983995825732553325850132667764394145051214306250467232827607483770967272512537042323477771193151600746655956047765930321963713164639173 : Int) * 1 * 6707849678455229872381855738946190661695610654318673518641813167680525010151315335296577459174972143264244009323862077077868028780463568041035904469018091716608 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G021082P03LogY) * q11EdgeS000G021082P03LogP6) / ((1 : Rat) - (q11EdgeS000G021082P03LogY ^ 2)))) = N3.frac (4374472948814983995825732553325850132667764394145051214306250467232827607483770967272512537042323477771193151600746655956047765930321963713164639173) (3353924839227614936190927869473095330847805327159336759320906583840262505075657667648288729587486071632122004661931038538934014390231784020517952234509045858304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G021082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G021082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G021082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G021082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((218001219331 : Int) * 1099511627776 - (872004877323 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G021082P03LogUp - q11EdgeS000G021082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872004877323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (872004877323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (872004877323 : Int) = (1 : Int) * 1099511627776 * (872004877323 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G021082P03LogUp - q11EdgeS000G021082P03LogDown) / q11EdgeS000G021082P03LogDown) = N3.frac (1) (872004877323) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3353924839227614936190927869473095330847805327159336759320906583840262505075657667648288729587486071632122004661931038538934014390231784020517952234509045858304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1404981676790647892362034318052086157344124545314223926722029571761874416925079536415762331533178449683727939454919696589468939619625634808 : Int) * 3353924839227614936190927869473095330847805327159336759320906583840262505075657667648288729587486071632122004661931038538934014390231784020517952234509045858304 - (4374472948814983995825732553325850132667764394145051214306250467232827607483770967272512537042323477771193151600746655956047765930321963713164639173 : Int) * 6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035) * (3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120 : Int) = (-898045088354761065152089068941781825384499751372736273129327088749209374905034556998244813325656181505470924655014344555890947258039101764521855773347879829137871 : Int) * 6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035 * 3353924839227614936190927869473095330847805327159336759320906583840262505075657667648288729587486071632122004661931038538934014390231784020517952234509045858304 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P03LogY) * q11EdgeS000G021082P03LogP6) / ((1 : Rat) - (q11EdgeS000G021082P03LogY ^ 2))))) = N3.frac (-898045088354761065152089068941781825384499751372736273129327088749209374905034556998244813325656181505470924655014344555890947258039101764521855773347879829137871) (3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G021082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (369432753496922993784000557827131758416100993430045505239071569856214827858198605168702457682947770379552928484395060492751005804130335859651397212110323712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-898045088354761065152089068941781825384499751372736273129327088749209374905034556998244813325656181505470924655014344555890947258039101764521855773347879829137871 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120) * (369432753496922993784000557827131758416100993430045505239071569856214827858198605168702457682947770379552928484395060492751005804130335859651397212110323712000000000000000000000 : Int) = (426498289411907184438645534424998250662111817314829332626073767892784408694312619610520441913920008598927394612572694098042950200679616848192615243972010631700253883290894382433 : Int) * 3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P03LogY) * q11EdgeS000G021082P03LogP6) / ((1 : Rat) - (q11EdgeS000G021082P03LogY ^ 2))))) + ((q11EdgeS000G021082P03LogK : Rat) * L2.lo)) = N3.frac (426498289411907184438645534424998250662111817314829332626073767892784408694312619610520441913920008598927394612572694098042950200679616848192615243972010631700253883290894382433) (369432753496922993784000557827131758416100993430045505239071569856214827858198605168702457682947770379552928484395060492751005804130335859651397212110323712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3353924839227614936190927869473095330847805327159336759320906583840262505075657667648288729587486071632122004661931038538934014390231784020517952234509045858304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1404981676790647892362034318052086157344124545314223926722029571761874416925079536415762331533178449683727939454919696589468939619625634808 : Int) * 3353924839227614936190927869473095330847805327159336759320906583840262505075657667648288729587486071632122004661931038538934014390231784020517952234509045858304 + (4374472948814983995825732553325850132667764394145051214306250467232827607483770967272512537042323477771193151600746655956047765930321963713164639173 : Int) * 6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035) * (3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120 : Int) = (-898045088344656032640326455911424383186317037566273737378852020444161936325726725224957302391256677544903157421362888375693222482780631425222812037170469512648241 : Int) * 6060491250877845526789141047613069405023921797939870700798788650648409228166223229975643084665007305762286015129096479701372488095211133035 * 3353924839227614936190927869473095330847805327159336759320906583840262505075657667648288729587486071632122004661931038538934014390231784020517952234509045858304 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P03LogY) * q11EdgeS000G021082P03LogP6) / ((1 : Rat) - (q11EdgeS000G021082P03LogY ^ 2))))) = N3.frac (-898045088344656032640326455911424383186317037566273737378852020444161936325726725224957302391256677544903157421362888375693222482780631425222812037170469512648241) (3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872004877323 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-898045088344656032640326455911424383186317037566273737378852020444161936325726725224957302391256677544903157421362888375693222482780631425222812037170469512648241 : Int) * 872004877323 + (1 : Int) * 3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120) * (3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120 : Int) = (-898045088340213645573409851695360510727662434992320726653337223245757772343911107206073286463861541728334877443745806215022906860662893154044899520801329421194801 : Int) * 3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120 * 872004877323 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P03LogY) * q11EdgeS000G021082P03LogP6) / ((1 : Rat) - (q11EdgeS000G021082P03LogY ^ 2))))) + ((q11EdgeS000G021082P03LogUp - q11EdgeS000G021082P03LogDown) / q11EdgeS000G021082P03LogDown)) = N3.frac (-898045088340213645573409851695360510727662434992320726653337223245757772343911107206073286463861541728334877443745806215022906860662893154044899520801329421194801) (3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G021082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (369432753496922993784000557827131758416100993430045505239071569856214827858198605168702457682947770379552928484395060492751005804130335859651397212110323712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-898045088340213645573409851695360510727662434992320726653337223245757772343911107206073286463861541728334877443745806215022906860662893154044899520801329421194801 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120) * (369432753496922993784000557827131758416100993430045505239071569856214827858198605168702457682947770379552928484395060492751005804130335859651397212110323712000000000000000000000 : Int) = (426498289413294534481601579921465564920633694580654451328985935995925208262026809521489464020903137050217867995199764636214550754968983504448517899171823123024723112956814248607 : Int) * 3873783189307895251300521689241425107129215152869033957015647104335503193362384606133773482673546412735100915384530349512468786620717710543698234830857947966341120 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P03LogY) * q11EdgeS000G021082P03LogP6) / ((1 : Rat) - (q11EdgeS000G021082P03LogY ^ 2))))) + ((q11EdgeS000G021082P03LogUp - q11EdgeS000G021082P03LogDown) / q11EdgeS000G021082P03LogDown)) + ((q11EdgeS000G021082P03LogK : Rat) * L2.hi)) = N3.frac (426498289413294534481601579921465564920633694580654451328985935995925208262026809521489464020903137050217867995199764636214550754968983504448517899171823123024723112956814248607) (369432753496922993784000557827131758416100993430045505239071569856214827858198605168702457682947770379552928484395060492751005804130335859651397212110323712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (369432753496922993784000557827131758416100993430045505239071569856214827858198605168702457682947770379552928484395060492751005804130335859651397212110323712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269350982001 : Int) * 369432753496922993784000557827131758416100993430045505239071569856214827858198605168702457682947770379552928484395060492751005804130335859651397212110323712000000000000000000000 ≤ (426498289411907184438645534424998250662111817314829332626073767892784408694312619610520441913920008598927394612572694098042950200679616848192615243972010631700253883290894382433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313045227166281396101786424759341645533629605994425805142028533895744131601091292465146083983606515086301121961624151657258896977811505758183688067128666017636410147802089259008 rfl
  have hInt115 : (426498289411907184438645534424998250662111817314829332626073767892784408694312619610520441913920008598927394612572694098042950200679616848192615243972010631700253883290894382433 : Int) * 1099511627776 < ((1269350982001 : Int)+1) * 369432753496922993784000557827131758416100993430045505239071569856214827858198605168702457682947770379552928484395060492751005804130335859651397212110323712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56387526330641597682214133067790112882471387435619700097043035960470696257107312703556373699341255293251806522770908835492108826318830101467709144981657694363589852197910740991 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P03LogY) * q11EdgeS000G021082P03LogP6) / ((1 : Rat) - (q11EdgeS000G021082P03LogY ^ 2))))) + ((q11EdgeS000G021082P03LogK : Rat) * L2.lo))) = N3.frac (1269350982001) 1099511627776 := root129_rdn_cert (1269350982001 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (369432753496922993784000557827131758416100993430045505239071569856214827858198605168702457682947770379552928484395060492751005804130335859651397212110323712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269350982006 : Int)-1) * 369432753496922993784000557827131758416100993430045505239071569856214827858198605168702457682947770379552928484395060492751005804130335859651397212110323712000000000000000000000 < (426498289413294534481601579921465564920633694580654451328985935995925208262026809521489464020903137050217867995199764636214550754968983504448517899171823123024723112956814248607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360721717204294527606474951417138364123890153061623486827429045286470904711042886150285033299101750301980614611472777948220264909315944346524402084832412058836750877152910508031 rfl
  have hInt119 : (426498289413294534481601579921465564920633694580654451328985935995925208262026809521489464020903137050217867995199764636214550754968983504448517899171823123024723112956814248607 : Int) * 1099511627776 ≤ (1269350982006 : Int) * 369432753496922993784000557827131758416100993430045505239071569856214827858198605168702457682947770379552928484395060492751005804130335859651397212110323712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8711036292628466177525606409993394292210840368422018411642524569743923147155719018417424383846020077572313872922282544530740894814391513126995127277911653163249122847089491968 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P03LogY) * q11EdgeS000G021082P03LogP6) / ((1 : Rat) - (q11EdgeS000G021082P03LogY ^ 2))))) + ((q11EdgeS000G021082P03LogUp - q11EdgeS000G021082P03LogDown) / q11EdgeS000G021082P03LogDown)) + ((q11EdgeS000G021082P03LogK : Rat) * L2.hi))) = N3.frac (1269350982006) 1099511627776 := root129_rup_cert (1269350982006 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G021082P03LogPositive.lo = N3.frac (1269350982001) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G021082P03LogPositive.hi = N3.frac (634675491003) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269350982001 : Int) * 1099511627776 = (1269350982001 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G021082P03LogY) * q11EdgeS000G021082P03LogP6) / ((1 : Rat) - (q11EdgeS000G021082P03LogY ^ 2))))) + ((q11EdgeS000G021082P03LogK : Rat) * L2.lo))) = q11EdgeS000G021082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269350982006 : Int) * 549755813888 = (634675491003 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G021082P03LogY * q11EdgeS000G021082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G021082P03LogY) * q11EdgeS000G021082P03LogP6) / ((1 : Rat) - (q11EdgeS000G021082P03LogY ^ 2))))) + ((q11EdgeS000G021082P03LogUp - q11EdgeS000G021082P03LogDown) / q11EdgeS000G021082P03LogDown)) + ((q11EdgeS000G021082P03LogK : Rat) * L2.hi))) = q11EdgeS000G021082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G021082P03LogValue : QI := ⟨((1269350982001 : Rat) / 1099511627776), ((634675491003 : Rat) / 549755813888)⟩
theorem q11EdgeS000G021082P03LogValue_exact : logI q11EdgeS000G021082P03LogArgument = q11EdgeS000G021082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G021082P03LogArgument q11EdgeS000G021082P03LogK q11EdgeS000G021082P03LogPositive q11EdgeS000G021082P03LogValue q11EdgeS000G021082P03LogK_exact q11EdgeS000G021082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P03LogArgument = N3.frac (19372931614057448256154233034472803806241) (6106836133517390061659470147510126562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6106836133517390061659470147510126562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6106836133517390061659470147510126562499 rfl
  have hInt7 : (0 : Int) * 6106836133517390061659470147510126562500 < (19372931614057448256154233034472803806241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19372931614057448256154233034472803806240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G021082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P03LogPositive.lo = N3.frac (1269350982001) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G021082P03LogPositive.hi = N3.frac (634675491003) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G021082P03LogValue.lo = N3.frac (1269350982001) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G021082P03LogValue.hi = N3.frac (634675491003) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269350982001 : Int) * 1099511627776 = (1269350982001 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G021082P03LogPositive.lo = q11EdgeS000G021082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (634675491003 : Int) * 549755813888 = (634675491003 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G021082P03LogPositive.hi = q11EdgeS000G021082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G021082P03AtanMagnitude : Rat := ((139155403267486100079 : Rat) / 2950483946875000000)
def q11EdgeS000G021082P03AtanReduced : Rat := ((2950483946875000000 : Rat) / 139155403267486100079)
def q11EdgeS000G021082P03AtanRatio : Rat := ((2950483946875000000 : Rat) / 139155403267486100079)
def q11EdgeS000G021082P03AtanDown : Rat := ((364261301 : Rat) / 17179869184)
def q11EdgeS000G021082P03AtanUp : Rat := ((23312723265 : Rat) / 1099511627776)
def q11EdgeS000G021082P03AtanIndex : Nat := 0
theorem q11EdgeS000G021082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G021082P03AtanArgument = q11EdgeS000G021082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G021082P03AtanArgument = N3.frac (139155403267486100079) (2950483946875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2950483946875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2950483946874999999 rfl
  have hInt5 : (0 : Int) * 2950483946875000000 ≤ (139155403267486100079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139155403267486100079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G021082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G021082P03AtanMagnitude = N3.frac (139155403267486100079) (2950483946875000000) := rfl
  have hInt8 : (2950483946875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2950483946875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139155403267486100079 : Int) * 2950483946875000000 = (139155403267486100079 : Int) * 2950483946875000000 := rfl
  have hBridge11 : q11EdgeS000G021082P03AtanArgument = q11EdgeS000G021082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G021082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G021082P03AtanMagnitude = q11EdgeS000G021082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G021082P03AtanMagnitude = N3.frac (139155403267486100079) (2950483946875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2950483946875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2950483946874999999 rfl
  have hInt5 : (1 : Int) * 2950483946875000000 < (139155403267486100079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136204919320611100078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G021082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2950483946875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139155403267486100079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139155403267486100079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2950483946875000000 * (139155403267486100079 : Int) = (2950483946875000000 : Int) * 1 * (139155403267486100079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G021082P03AtanMagnitude) = N3.frac (2950483946875000000) (139155403267486100079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G021082P03AtanReduced = N3.frac (2950483946875000000) (139155403267486100079) := rfl
  have hInt14 : (139155403267486100079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (139155403267486100079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2950483946875000000 : Int) * 139155403267486100079 = (2950483946875000000 : Int) * 139155403267486100079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G021082P03AtanMagnitude) = q11EdgeS000G021082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G021082P03AtanIndex_exact : atIdx q11EdgeS000G021082P03AtanReduced = q11EdgeS000G021082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G021082P03AtanReduced = N3.frac (2950483946875000000) (139155403267486100079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (139155403267486100079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139155403267486100078 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2950483946875000000 : Int) * 8 < (1 : Int) * 139155403267486100079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115551531692486100078 rfl
  have hBridge13 : q11EdgeS000G021082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G021082P03AtanIndex]
theorem q11EdgeS000G021082P03AtanRatio_exact : (q11EdgeS000G021082P03AtanReduced - (q11EdgeS000G021082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G021082P03AtanReduced * ((q11EdgeS000G021082P03AtanIndex : Rat) / 4)) = q11EdgeS000G021082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G021082P03AtanReduced = N3.frac (2950483946875000000) (139155403267486100079) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G021082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G021082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G021082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G021082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (139155403267486100079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139155403267486100079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2950483946875000000 : Int) * 1 - (0 : Int) * 139155403267486100079) * (139155403267486100079 : Int) = (2950483946875000000 : Int) * 139155403267486100079 * 1 := rfl
  have hBridge16 : (q11EdgeS000G021082P03AtanReduced - ((q11EdgeS000G021082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2950483946875000000) (139155403267486100079) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (139155403267486100079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2950483946875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 139155403267486100079 * 1 := rfl
  have hBridge22 : (q11EdgeS000G021082P03AtanReduced * ((q11EdgeS000G021082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G021082P03AtanReduced * ((q11EdgeS000G021082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (139155403267486100079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139155403267486100079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2950483946875000000 : Int) * 1 * (139155403267486100079 : Int) = (2950483946875000000 : Int) * 139155403267486100079 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P03AtanReduced - ((q11EdgeS000G021082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P03AtanReduced * ((q11EdgeS000G021082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2950483946875000000) (139155403267486100079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G021082P03AtanRatio = N3.frac (2950483946875000000) (139155403267486100079) := rfl
  have hInt35 : (139155403267486100079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (139155403267486100079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2950483946875000000 : Int) * 139155403267486100079 = (2950483946875000000 : Int) * 139155403267486100079 := rfl
  have hBridge38 : ((q11EdgeS000G021082P03AtanReduced - ((q11EdgeS000G021082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G021082P03AtanReduced * ((q11EdgeS000G021082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G021082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G021082P03AtanDown_exact : rdn q11EdgeS000G021082P03AtanRatio = q11EdgeS000G021082P03AtanDown := by
  have hBridge1 : q11EdgeS000G021082P03AtanRatio = N3.frac (2950483946875000000) (139155403267486100079) := rfl
  have hInt2 : 0 < (139155403267486100079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23312723264 : Int) * 139155403267486100079 ≤ (2950483946875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90263538291664462144 rfl
  have hInt4 : (2950483946875000000 : Int) * 1099511627776 < ((23312723264 : Int)+1) * 139155403267486100079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48891864975821637934 rfl
  have hBridge5 : (rdn q11EdgeS000G021082P03AtanRatio) = N3.frac (23312723264) 1099511627776 := root129_rdn_cert (23312723264 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23312723264 : Int) * 17179869184 = (364261301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G021082P03AtanRatio) = q11EdgeS000G021082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G021082P03AtanUp_exact : rup q11EdgeS000G021082P03AtanRatio = q11EdgeS000G021082P03AtanUp := by
  have hBridge1 : q11EdgeS000G021082P03AtanRatio = N3.frac (2950483946875000000) (139155403267486100079) := rfl
  have hInt2 : 0 < (139155403267486100079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23312723265 : Int)-1) * 139155403267486100079 < (2950483946875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90263538291664462143 rfl
  have hInt4 : (2950483946875000000 : Int) * 1099511627776 ≤ (23312723265 : Int) * 139155403267486100079 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48891864975821637935 rfl
  have hBridge5 : (rup q11EdgeS000G021082P03AtanRatio) = N3.frac (23312723265) 1099511627776 := root129_rup_cert (23312723265 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G021082P03AtanUp = N3.frac (23312723265) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23312723265 : Int) * 1099511627776 = (23312723265 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G021082P03AtanRatio) = q11EdgeS000G021082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G021082P03AtanH0 : Rat := ((7759552879624949434615930699852153392452169804042845172373508894818723419519070114787521017020056671784573 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS000G021082P03AtanH1 : Rat := ((8762412256539024560477823974144824527463955137384286032322756883803387342506867135067 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS000G021082P03AtanH2 : Rat := ((17812009524352597920290178720344858836741253272868719931450880013 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS000G021082P03AtanH3 : Rat := ((8621101936075995963862174707979177588326415 : Rat) / (693 * 2 ^ 136))
def q11EdgeS000G021082P03AtanH4 : Rat := ((3245432780314225171007 : Rat) / (99 * 2 ^ 68))
def q11EdgeS000G021082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G021082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G021082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G021082P03AtanP1 : Rat := ((132686295406212601 : Rat) / (1 * 2 ^ 68))
def q11EdgeS000G021082P03AtanP2 : Rat := ((17605652988624715183015267211185201 : Rat) / (1 * 2 ^ 136))
def q11EdgeS000G021082P03AtanP3 : Rat := ((2336028873267928695877211702063969596085851790917801 : Rat) / (1 * 2 ^ 204))
def q11EdgeS000G021082P03AtanP4 : Rat := ((309959017155870365601393681112332120820320334066950939526523121410401 : Rat) / (1 * 2 ^ 272))
def q11EdgeS000G021082P03AtanP5 : Rat := ((41127313714163134874234098012969884350745669814774578667068456496243948789052778663001 : Rat) / (1 * 2 ^ 340))
def q11EdgeS000G021082P03AtanP6 : Rat := ((5457030896741428468020590983584276737816351871801369928466121832884281739383750928360585818269938675601 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS000G021082P03AtanH6_exact : hsum (-q11EdgeS000G021082P03AtanDown ^ 2) 6 0 = q11EdgeS000G021082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364261301 : Int) * (364261301 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03AtanDown ^ 2) = (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) := pow_two q11EdgeS000G021082P03AtanDown
  have hBridge8 : (q11EdgeS000G021082P03AtanDown ^ 2) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P03AtanDown ^ 2)) = N3.frac (-132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G021082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G021082P03AtanH5_exact : hsum (-q11EdgeS000G021082P03AtanDown ^ 2) 5 1 = q11EdgeS000G021082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364261301 : Int) * (364261301 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03AtanDown ^ 2) = (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) := pow_two q11EdgeS000G021082P03AtanDown
  have hBridge8 : (q11EdgeS000G021082P03AtanDown ^ 2) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P03AtanDown ^ 2)) = N3.frac (-132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-132686295406212601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH6)) = q11EdgeS000G021082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P03AtanDown ^ 2) 5 0 q11EdgeS000G021082P03AtanH6 q11EdgeS000G021082P03AtanH5 q11EdgeS000G021082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_71da69074dbe74a9 : q11EdgeS000G021082P03AtanH4 = N3.frac (3245432780314225171007) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanH4_exact : hsum (-q11EdgeS000G021082P03AtanDown ^ 2) 4 2 = q11EdgeS000G021082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364261301 : Int) * (364261301 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03AtanDown ^ 2) = (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) := pow_two q11EdgeS000G021082P03AtanDown
  have hBridge8 : (q11EdgeS000G021082P03AtanDown ^ 2) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P03AtanDown ^ 2)) = N3.frac (-132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P03AtanH4 = N3.frac (3245432780314225171007) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_71da69074dbe74a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-132686295406212601 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-132686295406212601 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH5) = N3.frac (-132686295406212601) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-132686295406212601 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3245432780314225171007 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH5)) = N3.frac (3245432780314225171007) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3245432780314225171007 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3245432780314225171007 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH5)) = q11EdgeS000G021082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P03AtanDown ^ 2) 4 1 q11EdgeS000G021082P03AtanH5 q11EdgeS000G021082P03AtanH4 q11EdgeS000G021082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_19370460eefdeaf1 : q11EdgeS000G021082P03AtanH3 = N3.frac (8621101936075995963862174707979177588326415) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanH3_exact : hsum (-q11EdgeS000G021082P03AtanDown ^ 2) 3 3 = q11EdgeS000G021082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364261301 : Int) * (364261301 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03AtanDown ^ 2) = (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) := pow_two q11EdgeS000G021082P03AtanDown
  have hBridge8 : (q11EdgeS000G021082P03AtanDown ^ 2) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P03AtanDown ^ 2)) = N3.frac (-132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P03AtanH3 = N3.frac (8621101936075995963862174707979177588326415) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_19370460eefdeaf1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P03AtanH4 = N3.frac (3245432780314225171007) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_71da69074dbe74a9
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-132686295406212601 : Int) * (3245432780314225171007 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-430624452609779164798763253079423259207 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH4) = N3.frac (-430624452609779164798763253079423259207) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-430624452609779164798763253079423259207 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8621101936075995963862174707979177588326415 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH4)) = N3.frac (8621101936075995963862174707979177588326415) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8621101936075995963862174707979177588326415 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8621101936075995963862174707979177588326415 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH4)) = q11EdgeS000G021082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P03AtanDown ^ 2) 3 2 q11EdgeS000G021082P03AtanH4 q11EdgeS000G021082P03AtanH3 q11EdgeS000G021082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8da6dca91a62adbe : q11EdgeS000G021082P03AtanH2 = N3.frac (17812009524352597920290178720344858836741253272868719931450880013) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanH2_exact : hsum (-q11EdgeS000G021082P03AtanDown ^ 2) 2 4 = q11EdgeS000G021082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364261301 : Int) * (364261301 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03AtanDown ^ 2) = (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) := pow_two q11EdgeS000G021082P03AtanDown
  have hBridge8 : (q11EdgeS000G021082P03AtanDown ^ 2) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P03AtanDown ^ 2)) = N3.frac (-132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P03AtanH2 = N3.frac (17812009524352597920290178720344858836741253272868719931450880013) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_8da6dca91a62adbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P03AtanH3 = N3.frac (8621101936075995963862174707979177588326415) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_19370460eefdeaf1
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-132686295406212601 : Int) * (8621101936075995963862174707979177588326415 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-1143902078217250983819391906790420004986704438977405274155415 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH3) = N3.frac (-1143902078217250983819391906790420004986704438977405274155415) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-1143902078217250983819391906790420004986704438977405274155415 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17812009524352597920290178720344858836741253272868719931450880013 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH3)) = N3.frac (17812009524352597920290178720344858836741253272868719931450880013) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17812009524352597920290178720344858836741253272868719931450880013 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17812009524352597920290178720344858836741253272868719931450880013 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH3)) = q11EdgeS000G021082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P03AtanDown ^ 2) 2 3 q11EdgeS000G021082P03AtanH3 q11EdgeS000G021082P03AtanH2 q11EdgeS000G021082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e0c2d01ad2850c2f : q11EdgeS000G021082P03AtanH1 = N3.frac (8762412256539024560477823974144824527463955137384286032322756883803387342506867135067) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanH1_exact : hsum (-q11EdgeS000G021082P03AtanDown ^ 2) 1 5 = q11EdgeS000G021082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364261301 : Int) * (364261301 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03AtanDown ^ 2) = (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) := pow_two q11EdgeS000G021082P03AtanDown
  have hBridge8 : (q11EdgeS000G021082P03AtanDown ^ 2) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P03AtanDown ^ 2)) = N3.frac (-132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P03AtanH1 = N3.frac (8762412256539024560477823974144824527463955137384286032322756883803387342506867135067) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_e0c2d01ad2850c2f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P03AtanH2 = N3.frac (17812009524352597920290178720344858836741253272868719931450880013) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_8da6dca91a62adbe
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-132686295406212601 : Int) * (17812009524352597920290178720344858836741253272868719931450880013 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-2363409557526521209592050781598664614091343495484073325068636698309725508819643813 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH2) = N3.frac (-2363409557526521209592050781598664614091343495484073325068636698309725508819643813) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-2363409557526521209592050781598664614091343495484073325068636698309725508819643813 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8762412256539024560477823974144824527463955137384286032322756883803387342506867135067 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH2)) = N3.frac (8762412256539024560477823974144824527463955137384286032322756883803387342506867135067) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8762412256539024560477823974144824527463955137384286032322756883803387342506867135067 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8762412256539024560477823974144824527463955137384286032322756883803387342506867135067 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH2)) = q11EdgeS000G021082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P03AtanDown ^ 2) 1 4 q11EdgeS000G021082P03AtanH2 q11EdgeS000G021082P03AtanH1 q11EdgeS000G021082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a24636ad530bf832 : q11EdgeS000G021082P03AtanH0 = N3.frac (7759552879624949434615930699852153392452169804042845172373508894818723419519070114787521017020056671784573) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanH0_exact : hsum (-q11EdgeS000G021082P03AtanDown ^ 2) 0 6 = q11EdgeS000G021082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (364261301 : Int) * (364261301 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G021082P03AtanDown ^ 2) = (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) := pow_two q11EdgeS000G021082P03AtanDown
  have hBridge8 : (q11EdgeS000G021082P03AtanDown ^ 2) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G021082P03AtanDown ^ 2)) = N3.frac (-132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G021082P03AtanH0 = N3.frac (7759552879624949434615930699852153392452169804042845172373508894818723419519070114787521017020056671784573) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_a24636ad530bf832
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G021082P03AtanH1 = N3.frac (8762412256539024560477823974144824527463955137384286032322756883803387342506867135067) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_e0c2d01ad2850c2f
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-132686295406212601 : Int) * (8762412256539024560477823974144824527463955137384286032322756883803387342506867135067 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-1162652021142154965606802317506031239331843875215466054953340020815414120187560957219497166061984379267 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH1) = N3.frac (-1162652021142154965606802317506031239331843875215466054953340020815414120187560957219497166061984379267) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-1162652021142154965606802317506031239331843875215466054953340020815414120187560957219497166061984379267 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7759552879624949434615930699852153392452169804042845172373508894818723419519070114787521017020056671784573 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH1)) = N3.frac (7759552879624949434615930699852153392452169804042845172373508894818723419519070114787521017020056671784573) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7759552879624949434615930699852153392452169804042845172373508894818723419519070114787521017020056671784573 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7759552879624949434615930699852153392452169804042845172373508894818723419519070114787521017020056671784573 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G021082P03AtanDown ^ 2)) * q11EdgeS000G021082P03AtanH1)) = q11EdgeS000G021082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G021082P03AtanDown ^ 2) 0 5 q11EdgeS000G021082P03AtanH1 q11EdgeS000G021082P03AtanH0 q11EdgeS000G021082P03AtanH1_exact hBridge33
theorem q11EdgeS000G021082P03AtanP0_exact : (q11EdgeS000G021082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G021082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G021082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G021082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b51c32f2ba54f675 : q11EdgeS000G021082P03AtanP1 = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanP1_exact : (q11EdgeS000G021082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G021082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G021082P03AtanP1 = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_b51c32f2ba54f675
  have hBridge2 : q11EdgeS000G021082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (364261301 : Int) * (364261301 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P03AtanDown ^ 2) = (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) := pow_two q11EdgeS000G021082P03AtanDown
  have hBridge10 : (q11EdgeS000G021082P03AtanDown ^ 2) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (132686295406212601 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P03AtanP0 * (q11EdgeS000G021082P03AtanDown ^ 2)) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132686295406212601 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (132686295406212601 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P03AtanP0 * (q11EdgeS000G021082P03AtanDown ^ 2)) = q11EdgeS000G021082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P03AtanDown ^ 2) 0 q11EdgeS000G021082P03AtanP0 q11EdgeS000G021082P03AtanP1 q11EdgeS000G021082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9e7bb47e06368a18 : q11EdgeS000G021082P03AtanP2 = N3.frac (17605652988624715183015267211185201) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanP2_exact : (q11EdgeS000G021082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G021082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G021082P03AtanP2 = N3.frac (17605652988624715183015267211185201) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_9e7bb47e06368a18
  have hBridge2 : q11EdgeS000G021082P03AtanP1 = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_b51c32f2ba54f675
  have hBridge3 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (364261301 : Int) * (364261301 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P03AtanDown ^ 2) = (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) := pow_two q11EdgeS000G021082P03AtanDown
  have hBridge10 : (q11EdgeS000G021082P03AtanDown ^ 2) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132686295406212601 : Int) * (132686295406212601 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (17605652988624715183015267211185201 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P03AtanP1 * (q11EdgeS000G021082P03AtanDown ^ 2)) = N3.frac (17605652988624715183015267211185201) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17605652988624715183015267211185201 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (17605652988624715183015267211185201 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P03AtanP1 * (q11EdgeS000G021082P03AtanDown ^ 2)) = q11EdgeS000G021082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P03AtanDown ^ 2) 1 q11EdgeS000G021082P03AtanP1 q11EdgeS000G021082P03AtanP2 q11EdgeS000G021082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5264df5d96da5ca3 : q11EdgeS000G021082P03AtanP3 = N3.frac (2336028873267928695877211702063969596085851790917801) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanP3_exact : (q11EdgeS000G021082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G021082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G021082P03AtanP3 = N3.frac (2336028873267928695877211702063969596085851790917801) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_5264df5d96da5ca3
  have hBridge2 : q11EdgeS000G021082P03AtanP2 = N3.frac (17605652988624715183015267211185201) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_9e7bb47e06368a18
  have hBridge3 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (364261301 : Int) * (364261301 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P03AtanDown ^ 2) = (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) := pow_two q11EdgeS000G021082P03AtanDown
  have hBridge10 : (q11EdgeS000G021082P03AtanDown ^ 2) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17605652988624715183015267211185201 : Int) * (132686295406212601 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (2336028873267928695877211702063969596085851790917801 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P03AtanP2 * (q11EdgeS000G021082P03AtanDown ^ 2)) = N3.frac (2336028873267928695877211702063969596085851790917801) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2336028873267928695877211702063969596085851790917801 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (2336028873267928695877211702063969596085851790917801 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P03AtanP2 * (q11EdgeS000G021082P03AtanDown ^ 2)) = q11EdgeS000G021082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P03AtanDown ^ 2) 2 q11EdgeS000G021082P03AtanP2 q11EdgeS000G021082P03AtanP3 q11EdgeS000G021082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_df7c968febe36e42 : q11EdgeS000G021082P03AtanP4 = N3.frac (309959017155870365601393681112332120820320334066950939526523121410401) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanP4_exact : (q11EdgeS000G021082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G021082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G021082P03AtanP4 = N3.frac (309959017155870365601393681112332120820320334066950939526523121410401) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_df7c968febe36e42
  have hBridge2 : q11EdgeS000G021082P03AtanP3 = N3.frac (2336028873267928695877211702063969596085851790917801) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_5264df5d96da5ca3
  have hBridge3 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (364261301 : Int) * (364261301 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P03AtanDown ^ 2) = (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) := pow_two q11EdgeS000G021082P03AtanDown
  have hBridge10 : (q11EdgeS000G021082P03AtanDown ^ 2) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2336028873267928695877211702063969596085851790917801 : Int) * (132686295406212601 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (309959017155870365601393681112332120820320334066950939526523121410401 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P03AtanP3 * (q11EdgeS000G021082P03AtanDown ^ 2)) = N3.frac (309959017155870365601393681112332120820320334066950939526523121410401) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (309959017155870365601393681112332120820320334066950939526523121410401 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (309959017155870365601393681112332120820320334066950939526523121410401 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P03AtanP3 * (q11EdgeS000G021082P03AtanDown ^ 2)) = q11EdgeS000G021082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P03AtanDown ^ 2) 3 q11EdgeS000G021082P03AtanP3 q11EdgeS000G021082P03AtanP4 q11EdgeS000G021082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5ca30044637f4bc5 : q11EdgeS000G021082P03AtanP5 = N3.frac (41127313714163134874234098012969884350745669814774578667068456496243948789052778663001) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanP5_exact : (q11EdgeS000G021082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G021082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G021082P03AtanP5 = N3.frac (41127313714163134874234098012969884350745669814774578667068456496243948789052778663001) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_5ca30044637f4bc5
  have hBridge2 : q11EdgeS000G021082P03AtanP4 = N3.frac (309959017155870365601393681112332120820320334066950939526523121410401) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_df7c968febe36e42
  have hBridge3 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (364261301 : Int) * (364261301 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P03AtanDown ^ 2) = (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) := pow_two q11EdgeS000G021082P03AtanDown
  have hBridge10 : (q11EdgeS000G021082P03AtanDown ^ 2) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (309959017155870365601393681112332120820320334066950939526523121410401 : Int) * (132686295406212601 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (41127313714163134874234098012969884350745669814774578667068456496243948789052778663001 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P03AtanP4 * (q11EdgeS000G021082P03AtanDown ^ 2)) = N3.frac (41127313714163134874234098012969884350745669814774578667068456496243948789052778663001) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41127313714163134874234098012969884350745669814774578667068456496243948789052778663001 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (41127313714163134874234098012969884350745669814774578667068456496243948789052778663001 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P03AtanP4 * (q11EdgeS000G021082P03AtanDown ^ 2)) = q11EdgeS000G021082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P03AtanDown ^ 2) 4 q11EdgeS000G021082P03AtanP4 q11EdgeS000G021082P03AtanP5 q11EdgeS000G021082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_59acd4197e0a4314 : q11EdgeS000G021082P03AtanP6 = N3.frac (5457030896741428468020590983584276737816351871801369928466121832884281739383750928360585818269938675601) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanP6_exact : (q11EdgeS000G021082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G021082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G021082P03AtanP6 = N3.frac (5457030896741428468020590983584276737816351871801369928466121832884281739383750928360585818269938675601) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_59acd4197e0a4314
  have hBridge2 : q11EdgeS000G021082P03AtanP5 = N3.frac (41127313714163134874234098012969884350745669814774578667068456496243948789052778663001) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_5ca30044637f4bc5
  have hBridge3 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (364261301 : Int) * (364261301 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (132686295406212601 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G021082P03AtanDown ^ 2) = (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanDown) := pow_two q11EdgeS000G021082P03AtanDown
  have hBridge10 : (q11EdgeS000G021082P03AtanDown ^ 2) = N3.frac (132686295406212601) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41127313714163134874234098012969884350745669814774578667068456496243948789052778663001 : Int) * (132686295406212601 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (5457030896741428468020590983584276737816351871801369928466121832884281739383750928360585818269938675601 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G021082P03AtanP5 * (q11EdgeS000G021082P03AtanDown ^ 2)) = N3.frac (5457030896741428468020590983584276737816351871801369928466121832884281739383750928360585818269938675601) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5457030896741428468020590983584276737816351871801369928466121832884281739383750928360585818269938675601 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (5457030896741428468020590983584276737816351871801369928466121832884281739383750928360585818269938675601 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G021082P03AtanP5 * (q11EdgeS000G021082P03AtanDown ^ 2)) = q11EdgeS000G021082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G021082P03AtanDown ^ 2) 5 q11EdgeS000G021082P03AtanP5 q11EdgeS000G021082P03AtanP6 q11EdgeS000G021082P03AtanP5_exact hBridge19
def q11EdgeS000G021082P03AtanSeries : QI := ⟨((10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579 : Rat) / (45045 * 2 ^ 442)), ((10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS000G021082P03AtanShifted : QI := ⟨((10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579 : Rat) / (45045 * 2 ^ 442)), ((10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS000G021082P03AtanPositive : QI := ⟨((15120057451405098607645069900079007967939016284429654755787020688041559809662390944050668573297204822914364870968387473328052126121972482094795649093703 : Rat) / (859165191650390625 * 2 ^ 442)), ((15120057451413972924539702663434876779425765338508419303045656548328728073021550444841659239586491595110528461592667406966314891530138665019626661179321 : Rat) / (859165191650390625 * 2 ^ 442))⟩
def q11EdgeS000G021082P03AtanValue : QI := ⟨((851899797725 : Rat) / 549755813888), ((425949898863 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_876d8f5146542a42 : q11EdgeS000G021082P03AtanSeries.lo = N3.frac (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62ed14dc2c1e7f26 : q11EdgeS000G021082P03AtanSeries.hi = N3.frac (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanSeries_exact : atser q11EdgeS000G021082P03AtanRatio = q11EdgeS000G021082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G021082P03AtanRatio q11EdgeS000G021082P03AtanDown q11EdgeS000G021082P03AtanUp q11EdgeS000G021082P03AtanH0 q11EdgeS000G021082P03AtanP6 q11EdgeS000G021082P03AtanSeries
    q11EdgeS000G021082P03AtanDown_exact q11EdgeS000G021082P03AtanUp_exact q11EdgeS000G021082P03AtanH0_exact q11EdgeS000G021082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P03AtanDown = N3.frac (364261301) (17179869184) := rfl
  have hBridge5 : q11EdgeS000G021082P03AtanUp = N3.frac (23312723265) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G021082P03AtanH0 = N3.frac (7759552879624949434615930699852153392452169804042845172373508894818723419519070114787521017020056671784573) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_a24636ad530bf832
  have hBridge7 : q11EdgeS000G021082P03AtanP6 = N3.frac (5457030896741428468020590983584276737816351871801369928466121832884281739383750928360585818269938675601) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_59acd4197e0a4314
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (364261301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 364261301 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G021082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (364261301 : Int) * (7759552879624949434615930699852153392452169804042845172373508894818723419519070114787521017020056671784573 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (2826504827110480473112413352053985902386190953093561842230343607961740351953185274322721744224568986357978552709473 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanH0) = N3.frac (2826504827110480473112413352053985902386190953093561842230343607961740351953185274322721744224568986357978552709473) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (364261301 : Int) * (5457030896741428468020590983584276737816351871801369928466121832884281739383750928360585818269938675601 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (1987785174044229394359617366469278287661020231896152223725346473270933048838468051424584787285157431164637216901 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanP6) = N3.frac (1987785174044229394359617366469278287661020231896152223725346473270933048838468051424584787285157431164637216901) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1987785174044229394359617366469278287661020231896152223725346473270933048838468051424584787285157431164637216901 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (1987785174044229394359617366469278287661020231896152223725346473270933048838468051424584787285157431164637216901 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanP6) / (13 : Rat)) = N3.frac (1987785174044229394359617366469278287661020231896152223725346473270933048838468051424584787285157431164637216901) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((2826504827110480473112413352053985902386190953093561842230343607961740351953185274322721744224568986357978552709473 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (1987785174044229394359617366469278287661020231896152223725346473270933048838468051424584787285157431164637216901 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanH0) - ((q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanP6) / (13 : Rat))) = N3.frac (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((2826504827110480473112413352053985902386190953093561842230343607961740351953185274322721744224568986357978552709473 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (1987785174044229394359617366469278287661020231896152223725346473270933048838468051424584787285157431164637216901 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (10845080723112832861872438965780010381862860758734094427957268598600126701734958900750626043801368425234186571730645026875535831053502509 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanH0) + ((q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanP6) / (13 : Rat))) = N3.frac (10845080723112832861872438965780010381862860758734094427957268598600126701734958900750626043801368425234186571730645026875535831053502509) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23312723265 : Int) * 17179869184 - (364261301 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS000G021082P03AtanUp - q11EdgeS000G021082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10845080723112832861872438965780010381862860758734094427957268598600126701734958900750626043801368425234186571730645026875535831053502509 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 442 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanH0) + ((q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P03AtanUp - q11EdgeS000G021082P03AtanDown)) = N3.frac (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G021082P03AtanSeries.lo = N3.frac (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_876d8f5146542a42
  have hBridge52 : q11EdgeS000G021082P03AtanSeries.hi = N3.frac (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_62ed14dc2c1e7f26
  have hInt53 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanH0) - ((q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanP6) / (13 : Rat))) = q11EdgeS000G021082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanH0) + ((q11EdgeS000G021082P03AtanDown * q11EdgeS000G021082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G021082P03AtanUp - q11EdgeS000G021082P03AtanDown)) = q11EdgeS000G021082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d692deb7ef8a872e : q11EdgeS000G021082P03AtanShifted.lo = N3.frac (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a0dde5e12c05df1 : q11EdgeS000G021082P03AtanShifted.hi = N3.frac (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanShifted_exact : atanS q11EdgeS000G021082P03AtanReduced = q11EdgeS000G021082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G021082P03AtanReduced q11EdgeS000G021082P03AtanRatio q11EdgeS000G021082P03AtanIndex q11EdgeS000G021082P03AtanSeries q11EdgeS000G021082P03AtanShifted
    q11EdgeS000G021082P03AtanIndex_exact q11EdgeS000G021082P03AtanRatio_exact q11EdgeS000G021082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P03AtanSeries.lo = N3.frac (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_876d8f5146542a42
  have hBridge5 : q11EdgeS000G021082P03AtanSeries.hi = N3.frac (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_62ed14dc2c1e7f26
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G021082P03AtanSeries.lo) = N3.frac (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G021082P03AtanSeries.hi) = N3.frac (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G021082P03AtanShifted.lo = N3.frac (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_d692deb7ef8a872e
  have hBridge17 : q11EdgeS000G021082P03AtanShifted.hi = N3.frac (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_8a0dde5e12c05df1
  have hInt18 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G021082P03AtanSeries.lo) = q11EdgeS000G021082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G021082P03AtanSeries.hi) = q11EdgeS000G021082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G021082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f52bd198d6e9cbfb : q11EdgeS000G021082P03AtanPositive.lo = N3.frac (15120057451405098607645069900079007967939016284429654755787020688041559809662390944050668573297204822914364870968387473328052126121972482094795649093703) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_702514ed3bb7badf : q11EdgeS000G021082P03AtanPositive.hi = N3.frac (15120057451413972924539702663434876779425765338508419303045656548328728073021550444841659239586491595110528461592667406966314891530138665019626661179321) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS000G021082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G021082P03AtanPositive_exact : atanP q11EdgeS000G021082P03AtanMagnitude = q11EdgeS000G021082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G021082P03AtanMagnitude q11EdgeS000G021082P03AtanReduced q11EdgeS000G021082P03AtanShifted q11EdgeS000G021082P03AtanPositive
    q11EdgeS000G021082P03AtanReduced_exact q11EdgeS000G021082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P03AtanMagnitude = N3.frac (139155403267486100079) (2950483946875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2950483946875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2950483946874999999 rfl
  have hInt7 : (1 : Int) * 2950483946875000000 < (139155403267486100079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136204919320611100078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G021082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G021082P03AtanShifted.lo = N3.frac (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_d692deb7ef8a872e
  have hBridge24 : q11EdgeS000G021082P03AtanShifted.hi = N3.frac (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_8a0dde5e12c05df1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (10845080723578102644906138155464213898274363438250820817709238091141954904596452789285620490249737924988201806198766060401585474409990189 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (15120057451405098607645069900079007967939016284429654755787020688041559809662390944050668573297204822914364870968387473328052126121972482094795649093703 : Int) * 100000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P03AtanShifted.hi) = N3.frac (15120057451405098607645069900079007967939016284429654755787020688041559809662390944050668573297204822914364870968387473328052126121972482094795649093703) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (10845080723112832861858663614523883872159948610384462329423777728393086366824542249690858477772917841637814199154758885877564895140378579 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (15120057451413972924539702663434876779425765338508419303045656548328728073021550444841659239586491595110528461592667406966314891530138665019626661179321 : Int) * 200000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P03AtanShifted.lo) = N3.frac (15120057451413972924539702663434876779425765338508419303045656548328728073021550444841659239586491595110528461592667406966314891530138665019626661179321) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G021082P03AtanPositive.lo = N3.frac (15120057451405098607645069900079007967939016284429654755787020688041559809662390944050668573297204822914364870968387473328052126121972482094795649093703) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f52bd198d6e9cbfb
  have hBridge46 : q11EdgeS000G021082P03AtanPositive.hi = N3.frac (15120057451413972924539702663434876779425765338508419303045656548328728073021550444841659239586491595110528461592667406966314891530138665019626661179321) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_702514ed3bb7badf
  have hInt47 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (15120057451405098607645069900079007967939016284429654755787020688041559809662390944050668573297204822914364870968387473328052126121972482094795649093703 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (15120057451405098607645069900079007967939016284429654755787020688041559809662390944050668573297204822914364870968387473328052126121972482094795649093703 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G021082P03AtanShifted.hi) = q11EdgeS000G021082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (15120057451413972924539702663434876779425765338508419303045656548328728073021550444841659239586491595110528461592667406966314891530138665019626661179321 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (15120057451413972924539702663434876779425765338508419303045656548328728073021550444841659239586491595110528461592667406966314891530138665019626661179321 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G021082P03AtanShifted.lo) = q11EdgeS000G021082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G021082P03AtanValue_exact : atanI q11EdgeS000G021082P03AtanArgument = q11EdgeS000G021082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G021082P03AtanArgument q11EdgeS000G021082P03AtanMagnitude q11EdgeS000G021082P03AtanPositive q11EdgeS000G021082P03AtanValue
    q11EdgeS000G021082P03AtanMagnitude_exact q11EdgeS000G021082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P03AtanArgument = N3.frac (139155403267486100079) (2950483946875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2950483946875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2950483946874999999 rfl
  have hInt7 : (0 : Int) * 2950483946875000000 ≤ (139155403267486100079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139155403267486100079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G021082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G021082P03AtanPositive.lo = N3.frac (15120057451405098607645069900079007967939016284429654755787020688041559809662390944050668573297204822914364870968387473328052126121972482094795649093703) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f52bd198d6e9cbfb
  have hBridge10 : q11EdgeS000G021082P03AtanPositive.hi = N3.frac (15120057451413972924539702663434876779425765338508419303045656548328728073021550444841659239586491595110528461592667406966314891530138665019626661179321) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_702514ed3bb7badf
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1703799595450 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) ≤ (15120057451405098607645069900079007967939016284429654755787020688041559809662390944050668573297204822914364870968387473328052126121972482094795649093703 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6326704502222645045527143771887057876776879950614830993994128404127548455571674946327516957977138507716991893557267516403008022807778473099884681494528 rfl
  have hInt13 : (15120057451405098607645069900079007967939016284429654755787020688041559809662390944050668573297204822914364870968387473328052126121972482094795649093703 : Int) * 1099511627776 < ((1703799595450 : Int)+1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3430710058064238184918923956607098796761737866596392258236672588746327857717731787253392973504187062235897723454953100240440488065821526900115318505471 rfl
  have hBridge14 : (rdn q11EdgeS000G021082P03AtanPositive.lo) = N3.frac (1703799595450) 1099511627776 := root129_rdn_cert (1703799595450 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1703799595452 : Int)-1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) < (15120057451413972924539702663434876779425765338508419303045656548328728073021550444841659239586491595110528461592667406966314891530138665019626661179321 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6326704556153488930233397323898840307808921604786000959353819462890192576199975260103115633964540847451024139044598050503584342731701221083260540420095 rfl
  have hInt17 : (15120057451413972924539702663434876779425765338508419303045656548328728073021550444841659239586491595110528461592667406966314891530138665019626661179321 : Int) * 1099511627776 ≤ (1703799595452 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3430710004133394300212670404595316365729696212425222292876981529983683737089431473477794297516784722501865477967622566139864168141898778916739459579904 rfl
  have hBridge18 : (rup q11EdgeS000G021082P03AtanPositive.hi) = N3.frac (1703799595452) 1099511627776 := root129_rup_cert (1703799595452 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G021082P03AtanValue.lo = N3.frac (851899797725) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G021082P03AtanValue.hi = N3.frac (425949898863) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703799595450 : Int) * 549755813888 = (851899797725 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G021082P03AtanPositive.lo) = q11EdgeS000G021082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703799595452 : Int) * 274877906944 = (425949898863 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G021082P03AtanPositive.hi) = q11EdgeS000G021082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G021082P03 : EV := ⟨⟨((-190851857765 : Rat) / 274877906944), ((-381703715527 : Rat) / 549755813888)⟩, ⟨((1269350982001 : Rat) / 2199023255552), ((634675491003 : Rat) / 1099511627776)⟩, ⟨((851899797725 : Rat) / 549755813888), ((425949898863 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G021082P03AtU_exact : edge q11EdgeS000G021082P03U q11EdgeS000G021082Y = q11EdgeS000G021082P03 := by
  refine q11Edge082_exact q11EdgeS000G021082P03U q11EdgeS000G021082Y q11EdgeS000G021082P03LogArgument q11EdgeS000G021082P03AtanArgument q11EdgeS000G021082P03LogValue q11EdgeS000G021082P03AtanValue q11EdgeS000G021082P03
    q11EdgeS000G021082P03LogArgument_exact q11EdgeS000G021082P03AtanArgument_exact q11EdgeS000G021082P03LogValue_exact q11EdgeS000G021082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G021082P03U = N3.frac (139155403267486100079) (78146248364956011250) := rfl
  have hBridge5 : q11EdgeS000G021082Y = N3.frac (2360387157500000) (62516998691964809) := rfl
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
  have hInt17 : 0 < (78146248364956011250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78146248364956011249 rfl
  have hInt18 : (0 : Int) * 78146248364956011250 ≤ (139155403267486100079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139155403267486100079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G021082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62516998691964809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62516998691964808 rfl
  have hInt22 : (0 : Int) * 62516998691964809 ≤ (2360387157500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2360387157500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G021082P03LogValue.lo = N3.frac (1269350982001) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G021082P03LogValue.hi = N3.frac (634675491003) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1269350982001 : Int) * (2199023255552 : Int) = (1269350982001 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.lo) = N3.frac (1269350982001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (634675491003 : Int) * (1099511627776 : Int) = (634675491003 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.hi) = N3.frac (634675491003) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G021082P03AtanValue.lo = N3.frac (851899797725) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G021082P03AtanValue.hi = N3.frac (425949898863) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1269350982001 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929672273551 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.lo) - (1 : Rat)) = N3.frac (-929672273551) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78146248364956011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171845417488680724888247336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (139155403267486100079 : Int) * (-929672273551 : Int) * (171845417488680724888247336960000 : Int) = (-129368920132590056856734250710529 : Int) * 78146248364956011250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.lo) - (1 : Rat))) = N3.frac (-129368920132590056856734250710529) (171845417488680724888247336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2360387157500000 : Int) * (851899797725 : Int) * (1074033859304254530551545856 : Int) = (62837916938341803646484375 : Int) * 62516998691964809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G021082Y * q11EdgeS000G021082P03AtanValue.lo) = N3.frac (62837916938341803646484375) (1074033859304254530551545856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171845417488680724888247336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074033859304254530551545856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171845417488680724888247336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129368920132590056856734250710529 : Int) * 1074033859304254530551545856 + (62837916938341803646484375 : Int) * 171845417488680724888247336960000) * (171845417488680724888247336960000 : Int) = (-119314853422455368273296750710529 : Int) * 171845417488680724888247336960000 * 1074033859304254530551545856 := rfl
  have hBridge57 : ((q11EdgeS000G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P03AtanValue.lo)) = N3.frac (-119314853422455368273296750710529) (171845417488680724888247336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((634675491003 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464836136773 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.hi) - (1 : Rat)) = N3.frac (-464836136773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78146248364956011250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (85922708744340362444123668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (139155403267486100079 : Int) * (-464836136773 : Int) * (85922708744340362444123668480000 : Int) = (-64684460065947139920198410105067 : Int) * 78146248364956011250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.hi) - (1 : Rat))) = N3.frac (-64684460065947139920198410105067) (85922708744340362444123668480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62516998691964809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537016929652127265275772928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2360387157500000 : Int) * (425949898863 : Int) * (537016929652127265275772928 : Int) = (31418958469207782872578125 : Int) * 62516998691964809 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G021082Y * q11EdgeS000G021082P03AtanValue.hi) = N3.frac (31418958469207782872578125) (537016929652127265275772928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (85922708744340362444123668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537016929652127265275772928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (85922708744340362444123668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-64684460065947139920198410105067 : Int) * 537016929652127265275772928 + (31418958469207782872578125 : Int) * 85922708744340362444123668480000) * (85922708744340362444123668480000 : Int) = (-59657426710873894660585910105067 : Int) * 85922708744340362444123668480000 * 537016929652127265275772928 := rfl
  have hBridge77 : ((q11EdgeS000G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P03AtanValue.hi)) = N3.frac (-59657426710873894660585910105067) (85922708744340362444123668480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171845417488680724888247336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-763407431060 : Int) * 171845417488680724888247336960000 ≤ (-119314853422455368273296750710529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88202254593448286894364605546496 rfl
  have hInt80 : (-119314853422455368273296750710529 : Int) * 1099511627776 < ((-763407431060 : Int)+1) * 171845417488680724888247336960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83643162895232437993882731413503 rfl
  have hBridge81 : (rdn ((q11EdgeS000G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P03AtanValue.lo))) = N3.frac (-763407431060) 1099511627776 := root129_rdn_cert (-763407431060 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (85922708744340362444123668480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-763407431054 : Int)-1) * 85922708744340362444123668480000 < (-59657426710873894660585910105067 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3483226290481685526652290859007 rfl
  have hInt84 : (-59657426710873894660585910105067 : Int) * 1099511627776 ≤ (-763407431054 : Int) * 85922708744340362444123668480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82439482453858676917471377620992 rfl
  have hBridge85 : (rup ((q11EdgeS000G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P03AtanValue.hi))) = N3.frac (-763407431054) 1099511627776 := root129_rup_cert (-763407431054 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G021082P03.g.lo = N3.frac (-190851857765) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-763407431060 : Int) * 274877906944 = (-190851857765 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P03AtanValue.lo))) = q11EdgeS000G021082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G021082P03.g.hi = N3.frac (-381703715527) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-763407431054 : Int) * 549755813888 = (-381703715527 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G021082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G021082Y * q11EdgeS000G021082P03AtanValue.hi))) = q11EdgeS000G021082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G021082P03.l.lo = N3.frac (1269350982001) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1269350982001 : Int) * 2199023255552 = (1269350982001 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.lo) = q11EdgeS000G021082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G021082P03.l.hi = N3.frac (634675491003) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (634675491003 : Int) * 1099511627776 = (634675491003 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G021082P03LogValue.hi) = q11EdgeS000G021082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G021082P03.a.lo = N3.frac (851899797725) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (851899797725 : Int) * 549755813888 = (851899797725 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G021082P03AtanValue.lo = q11EdgeS000G021082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G021082P03.a.hi = N3.frac (425949898863) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425949898863 : Int) * 274877906944 = (425949898863 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G021082P03AtanValue.hi = q11EdgeS000G021082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G021082P03_exact : edge (q11EdgeS000G021082X - pinnedEdge 3) q11EdgeS000G021082Y = q11EdgeS000G021082P03 := by
  rw [q11EdgeS000G021082P03U_exact]
  exact q11EdgeS000G021082P03AtU_exact

end Li2Lean.P0.Q11Data
end
