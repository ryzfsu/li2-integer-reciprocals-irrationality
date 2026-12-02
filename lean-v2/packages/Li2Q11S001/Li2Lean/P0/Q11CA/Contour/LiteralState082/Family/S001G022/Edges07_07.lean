/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G022.Coordinates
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
def q11EdgeS001G022082P07U : Rat := ((49940045461555310507 : Rat) / 39152401222117855625)
def q11EdgeS001G022082P07LogArgument : Rat := ((2512424195347064552507539193463184597049 : Rat) / 1532910521457695754716553037448344140625)
def q11EdgeS001G022082P07AtanArgument : Rat := ((49940045461555310507 : Rat) / 4291393089062500000)
theorem q11EdgeS001G022082P07U_exact : q11EdgeS001G022082X - pinnedEdge 7 = q11EdgeS001G022082P07U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39152401222117855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 32 - (36 : Int) * 313219209776942845000) * (39152401222117855625 : Int) = (49940045461555310507 : Int) * 313219209776942845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G022082X - pinnedEdge 7) = N3.frac (49940045461555310507) (39152401222117855625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082P07U = N3.frac (49940045461555310507) (39152401222117855625) := rfl
  have hInt9 : (39152401222117855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39152401222117855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49940045461555310507 : Int) * 39152401222117855625 = (49940045461555310507 : Int) * 39152401222117855625 := rfl
  have hBridge12 : (q11EdgeS001G022082X - pinnedEdge 7) = q11EdgeS001G022082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082P07LogArgument_exact : q11EdgeS001G022082P07U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082P07LogArgument := by
  have hBridge1 : q11EdgeS001G022082P07U = N3.frac (49940045461555310507) (39152401222117855625) := rfl
  have hInt2 : (39152401222117855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39152401222117855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1532910521457695754716553037448344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49940045461555310507 : Int) * (49940045461555310507 : Int) * (1532910521457695754716553037448344140625 : Int) = (2494008140702211166450410287213184597049 : Int) * 39152401222117855625 * 39152401222117855625 := rfl
  have hBridge6 : (q11EdgeS001G022082P07U * q11EdgeS001G022082P07U) = N3.frac (2494008140702211166450410287213184597049) (1532910521457695754716553037448344140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07U ^ 2) = (q11EdgeS001G022082P07U * q11EdgeS001G022082P07U) := pow_two q11EdgeS001G022082P07U
  have hBridge8 : (q11EdgeS001G022082P07U ^ 2) = N3.frac (2494008140702211166450410287213184597049) (1532910521457695754716553037448344140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt10 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6866228942500000 : Int) * (6866228942500000 : Int) * (3924250934931701132074375775867761 : Int) = (47145099890824668306250000000000 : Int) * 62643841955388569 * 62643841955388569 := rfl
  have hBridge14 : (q11EdgeS001G022082Y * q11EdgeS001G022082Y) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G022082Y ^ 2) = (q11EdgeS001G022082Y * q11EdgeS001G022082Y) := pow_two q11EdgeS001G022082Y
  have hBridge16 : (q11EdgeS001G022082Y ^ 2) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := hBridge15.trans hBridge14
  have hInt17 : (1532910521457695754716553037448344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1532910521457695754716553037448344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2494008140702211166450410287213184597049 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 1532910521457695754716553037448344140625) * (1532910521457695754716553037448344140625 : Int) = (2512424195347064552507539193463184597049 : Int) * 1532910521457695754716553037448344140625 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082P07U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (2512424195347064552507539193463184597049) (1532910521457695754716553037448344140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082P07LogArgument = N3.frac (2512424195347064552507539193463184597049) (1532910521457695754716553037448344140625) := rfl
  have hInt23 : (1532910521457695754716553037448344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1532910521457695754716553037448344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2512424195347064552507539193463184597049 : Int) * 1532910521457695754716553037448344140625 = (2512424195347064552507539193463184597049 : Int) * 1532910521457695754716553037448344140625 := rfl
  have hBridge26 : ((q11EdgeS001G022082P07U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082P07AtanArgument_exact : q11EdgeS001G022082P07U / q11EdgeS001G022082Y = q11EdgeS001G022082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G022082P07U = N3.frac (49940045461555310507) (39152401222117855625) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (39152401222117855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4291393089062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49940045461555310507 : Int) * 62643841955388569 * (4291393089062500000 : Int) = (49940045461555310507 : Int) * 39152401222117855625 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082P07U / q11EdgeS001G022082Y) = N3.frac (49940045461555310507) (4291393089062500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082P07AtanArgument = N3.frac (49940045461555310507) (4291393089062500000) := rfl
  have hInt10 : (4291393089062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4291393089062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49940045461555310507 : Int) * 4291393089062500000 = (49940045461555310507 : Int) * 4291393089062500000 := rfl
  have hBridge13 : (q11EdgeS001G022082P07U / q11EdgeS001G022082Y) = q11EdgeS001G022082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082P07LogK : Int := 1
def q11EdgeS001G022082P07LogDown : Rat := ((901043987245 : Rat) / 1099511627776)
def q11EdgeS001G022082P07LogUp : Rat := ((450521993623 : Rat) / 549755813888)
def q11EdgeS001G022082P07LogY : Rat := ((-198467640531 : Rat) / 2000555615021)
theorem q11EdgeS001G022082P07LogK_exact : logRed q11EdgeS001G022082P07LogArgument = q11EdgeS001G022082P07LogK := by
  have hBridge1 : q11EdgeS001G022082P07LogArgument = N3.frac (2512424195347064552507539193463184597049) (1532910521457695754716553037448344140625) := rfl
  have hInt2 : (1532910521457695754716553037448344140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (25500202752190319683879581675331184824 : Int) * 2512424195347064552507539193463184597049 + (-41794563664378144428031938485044929991 : Int) * 1532910521457695754716553037448344140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082P07LogArgument.num = (2512424195347064552507539193463184597049 : Int) ∧ q11EdgeS001G022082P07LogArgument.den = (1532910521457695754716553037448344140625 : Nat) := N3.canonical hInt2 (25500202752190319683879581675331184824) (-41794563664378144428031938485044929991) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2512424195347064552507539193463184597049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2512424195347064552507539193463184597049 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2512424195347064552507539193463184597049 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1532910521457695754716553037448344140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1532910521457695754716553037448344140625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1532910521457695754716553037448344140625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1532910521457695754716553037448344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1532910521457695754716553037448344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2512424195347064552507539193463184597049 : Int) * 1 * (1532910521457695754716553037448344140625 : Int) = (2512424195347064552507539193463184597049 : Int) * 1532910521457695754716553037448344140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082P07LogArgument / pow2z (0 : Int)) = N3.frac (2512424195347064552507539193463184597049) (1532910521457695754716553037448344140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1532910521457695754716553037448344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1532910521457695754716553037448344140624 rfl
  have hInt41 : (4 : Int) * 1532910521457695754716553037448344140625 < (2512424195347064552507539193463184597049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1405630500210410638656405430596177228646 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G022082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G022082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2512424195347064552507539193463184597049 : Int) - (Nat.log2 1532910521457695754716553037448344140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G022082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G022082P07LogDown_exact : rdn (q11EdgeS001G022082P07LogArgument / pow2z q11EdgeS001G022082P07LogK) = q11EdgeS001G022082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G022082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P07LogArgument = N3.frac (2512424195347064552507539193463184597049) (1532910521457695754716553037448344140625) := rfl
  have hInt10 : (1532910521457695754716553037448344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3065821042915391509433106074896688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2512424195347064552507539193463184597049 : Int) * 1 * (3065821042915391509433106074896688281250 : Int) = (2512424195347064552507539193463184597049 : Int) * 1532910521457695754716553037448344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P07LogArgument / pow2z q11EdgeS001G022082P07LogK) = N3.frac (2512424195347064552507539193463184597049) (3065821042915391509433106074896688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3065821042915391509433106074896688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901043987245 : Int) * 3065821042915391509433106074896688281250 ≤ (2512424195347064552507539193463184597049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1749326551088513786880664646750663376774 rfl
  have hInt18 : (2512424195347064552507539193463184597049 : Int) * 1099511627776 < ((901043987245 : Int)+1) * 3065821042915391509433106074896688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1316494491826877722552441428146024904475 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082P07LogArgument / pow2z q11EdgeS001G022082P07LogK)) = N3.frac (901043987245) 1099511627776 := root129_rdn_cert (901043987245 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P07LogDown = N3.frac (901043987245) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901043987245 : Int) * 1099511627776 = (901043987245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082P07LogArgument / pow2z q11EdgeS001G022082P07LogK)) = q11EdgeS001G022082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P07LogUp_exact : rup (q11EdgeS001G022082P07LogArgument / pow2z q11EdgeS001G022082P07LogK) = q11EdgeS001G022082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G022082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P07LogArgument = N3.frac (2512424195347064552507539193463184597049) (1532910521457695754716553037448344140625) := rfl
  have hInt10 : (1532910521457695754716553037448344140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3065821042915391509433106074896688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2512424195347064552507539193463184597049 : Int) * 1 * (3065821042915391509433106074896688281250 : Int) = (2512424195347064552507539193463184597049 : Int) * 1532910521457695754716553037448344140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P07LogArgument / pow2z q11EdgeS001G022082P07LogK) = N3.frac (2512424195347064552507539193463184597049) (3065821042915391509433106074896688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3065821042915391509433106074896688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901043987246 : Int)-1) * 3065821042915391509433106074896688281250 < (2512424195347064552507539193463184597049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1749326551088513786880664646750663376773 rfl
  have hInt18 : (2512424195347064552507539193463184597049 : Int) * 1099511627776 ≤ (901043987246 : Int) * 3065821042915391509433106074896688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1316494491826877722552441428146024904476 rfl
  have hBridge19 : (rup (q11EdgeS001G022082P07LogArgument / pow2z q11EdgeS001G022082P07LogK)) = N3.frac (901043987246) 1099511627776 := root129_rup_cert (901043987246 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P07LogUp = N3.frac (450521993623) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901043987246 : Int) * 549755813888 = (450521993623 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082P07LogArgument / pow2z q11EdgeS001G022082P07LogK)) = q11EdgeS001G022082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P07LogY_exact : logCoordinate q11EdgeS001G022082P07LogDown = q11EdgeS001G022082P07LogY := by
  have hBridge1 : q11EdgeS001G022082P07LogDown = N3.frac (901043987245) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((901043987245 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-198467640531 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082P07LogDown - (1 : Rat)) = N3.frac (-198467640531) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((901043987245 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2000555615021 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082P07LogDown + (1 : Rat)) = N3.frac (2000555615021) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-198467640531 : Int) * 1099511627776 * (2000555615021 : Int) = (-198467640531 : Int) * 1099511627776 * (2000555615021 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082P07LogDown - (1 : Rat)) / (q11EdgeS001G022082P07LogDown + (1 : Rat))) = N3.frac (-198467640531) (2000555615021) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082P07LogDown = ((q11EdgeS001G022082P07LogDown - (1 : Rat)) / (q11EdgeS001G022082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082P07LogDown = N3.frac (-198467640531) (2000555615021) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt23 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-198467640531 : Int) * 2000555615021 = (-198467640531 : Int) * 2000555615021 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082P07LogDown = q11EdgeS001G022082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082P07LogH0 : Rat := ((396641263505485140094864107475693369442957502803517788040551815661070347857515109967006413050958220985097609976476486561610092 : Rat) / 395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385)
def q11EdgeS001G022082P07LogH1 : Rat := ((99366695276899157102358904393604113971870647755014558547986090198759895326568618478203423631105818561 : Rat) / 296337776304348320643018773793060972974014093475544407782536118091554464514591161207208477761189161955)
def q11EdgeS001G022082P07LogH2 : Rat := ((4971188899288128140042015074508046899564499095384942054937359584980472607072 : Rat) / 24681099597544292272578399373231584759119032373714653664494189037747530606585)
def q11EdgeS001G022082P07LogH3 : Rat := ((177555260695249810182859088009081030235767094426791 : Rat) / 1233369606009888686184876922458899161041947523595037)
def q11EdgeS001G022082P07LogH4 : Rat := ((44378955095754047274792500 : Rat) / 396220054110413104522213659)
def q11EdgeS001G022082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P07LogP1 : Rat := ((39389404337942233961961 : Rat) / 4002222768792051560830441)
def q11EdgeS001G022082P07LogP2 : Rat := ((1551525174097902478585358417688786723194965521 : Rat) / 16017787091037515404998401590375313779765552254481)
def q11EdgeS001G022082P07LogP3 : Rat := ((61113652423038499664465663428907437491307920808321991556100620546681 : Rat) / 64106752201413746162541297073328791582127356814843256271413478020123456121)
def q11EdgeS001G022082P07LogP4 : Rat := ((2407230365859526596253943881027075560670344414974745812615393625533938567653166920378801441 : Rat) / 256569503293808069820795475145507335908237310368436716694836465880133735510468537841738941784579361)
def q11EdgeS001G022082P07LogP5 : Rat := ((94819370215413507848228594356646708467787065149933714504065458431348170588693607956022320068084632729669965985801 : Rat) / 1026848307860145926004272985425690816522962849876513532189737188261224617338910672279535314701987434884148043378381029128201)
def q11EdgeS001G022082P07LogP6 : Rat := ((3734878512483959481154114839848866979634099602783253343487286244781333894482760783283537351334133549413012929545288896145686383300115761 : Rat) / 4109675677813466189833470385705048385725902650188531055420751213341668825213370050945869576087536266426544410668429218197578382766951162253812366641)
theorem q11EdgeS001G022082P07LogH6_exact : hsum (q11EdgeS001G022082P07LogY ^ 2) 6 0 = q11EdgeS001G022082P07LogH6 := by
  have hBridge1 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt2 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge6 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge8 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082P07LogH5_exact : hsum (q11EdgeS001G022082P07LogY ^ 2) 5 1 = q11EdgeS001G022082P07LogH5 := by
  have hBridge1 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt2 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge6 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge8 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39389404337942233961961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4002222768792051560830441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH6)) = q11EdgeS001G022082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P07LogY ^ 2) 5 0 q11EdgeS001G022082P07LogH6 q11EdgeS001G022082P07LogH5 q11EdgeS001G022082P07LogH6_exact hBridge32
theorem q11EdgeS001G022082P07LogH4_exact : hsum (q11EdgeS001G022082P07LogY ^ 2) 4 2 = q11EdgeS001G022082P07LogH4 := by
  have hBridge1 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt2 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge6 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge8 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P07LogH4 = N3.frac (44378955095754047274792500) (396220054110413104522213659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44024450456712567169134851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39389404337942233961961 : Int) * (1 : Int) * (44024450456712567169134851 : Int) = (39389404337942233961961 : Int) * 4002222768792051560830441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH5) = N3.frac (39389404337942233961961) (44024450456712567169134851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44024450456712567169134851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396220054110413104522213659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44024450456712567169134851 + (39389404337942233961961 : Int) * 9) * (396220054110413104522213659 : Int) = (44378955095754047274792500 : Int) * 9 * 44024450456712567169134851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH5)) = N3.frac (44378955095754047274792500) (396220054110413104522213659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396220054110413104522213659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396220054110413104522213659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44378955095754047274792500 : Int) * 396220054110413104522213659 = (44378955095754047274792500 : Int) * 396220054110413104522213659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH5)) = q11EdgeS001G022082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P07LogY ^ 2) 4 1 q11EdgeS001G022082P07LogH5 q11EdgeS001G022082P07LogH4 q11EdgeS001G022082P07LogH5_exact hBridge32
theorem q11EdgeS001G022082P07LogH3_exact : hsum (q11EdgeS001G022082P07LogY ^ 2) 3 3 = q11EdgeS001G022082P07LogH3 := by
  have hBridge1 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt2 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge6 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge8 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P07LogH3 = N3.frac (177555260695249810182859088009081030235767094426791) (1233369606009888686184876922458899161041947523595037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P07LogH4 = N3.frac (44378955095754047274792500) (396220054110413104522213659) := rfl
  have hInt19 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396220054110413104522213659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176195658001412669454982417494128451577421074799291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39389404337942233961961 : Int) * (44378955095754047274792500 : Int) * (176195658001412669454982417494128451577421074799291 : Int) = (194228956262448675410952930707511236906574232500 : Int) * 4002222768792051560830441 * 396220054110413104522213659 := rfl
  have hBridge23 : ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH4) = N3.frac (194228956262448675410952930707511236906574232500) (176195658001412669454982417494128451577421074799291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176195658001412669454982417494128451577421074799291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1233369606009888686184876922458899161041947523595037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176195658001412669454982417494128451577421074799291 + (194228956262448675410952930707511236906574232500 : Int) * 7) * (1233369606009888686184876922458899161041947523595037 : Int) = (177555260695249810182859088009081030235767094426791 : Int) * 7 * 176195658001412669454982417494128451577421074799291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH4)) = N3.frac (177555260695249810182859088009081030235767094426791) (1233369606009888686184876922458899161041947523595037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1233369606009888686184876922458899161041947523595037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1233369606009888686184876922458899161041947523595037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177555260695249810182859088009081030235767094426791 : Int) * 1233369606009888686184876922458899161041947523595037 = (177555260695249810182859088009081030235767094426791 : Int) * 1233369606009888686184876922458899161041947523595037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH4)) = q11EdgeS001G022082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P07LogY ^ 2) 3 2 q11EdgeS001G022082P07LogH4 q11EdgeS001G022082P07LogH3 q11EdgeS001G022082P07LogH4_exact hBridge32
theorem q11EdgeS001G022082P07LogH2_exact : hsum (q11EdgeS001G022082P07LogY ^ 2) 2 4 = q11EdgeS001G022082P07LogH2 := by
  have hBridge1 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt2 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge6 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge8 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P07LogH2 = N3.frac (4971188899288128140042015074508046899564499095384942054937359584980472607072) (24681099597544292272578399373231584759119032373714653664494189037747530606585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P07LogH3 = N3.frac (177555260695249810182859088009081030235767094426791) (1233369606009888686184876922458899161041947523595037) := rfl
  have hInt19 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1233369606009888686184876922458899161041947523595037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4936219919508858454515679874646316951823806474742930732898837807549506121317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39389404337942233961961 : Int) * (177555260695249810182859088009081030235767094426791 : Int) * (4936219919508858454515679874646316951823806474742930732898837807549506121317 : Int) = (6993795955853937105267039972345989548138524128402264407704355486193297151 : Int) * 4002222768792051560830441 * 1233369606009888686184876922458899161041947523595037 := rfl
  have hBridge23 : ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH3) = N3.frac (6993795955853937105267039972345989548138524128402264407704355486193297151) (4936219919508858454515679874646316951823806474742930732898837807549506121317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4936219919508858454515679874646316951823806474742930732898837807549506121317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24681099597544292272578399373231584759119032373714653664494189037747530606585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4936219919508858454515679874646316951823806474742930732898837807549506121317 + (6993795955853937105267039972345989548138524128402264407704355486193297151 : Int) * 5) * (24681099597544292272578399373231584759119032373714653664494189037747530606585 : Int) = (4971188899288128140042015074508046899564499095384942054937359584980472607072 : Int) * 5 * 4936219919508858454515679874646316951823806474742930732898837807549506121317 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH3)) = N3.frac (4971188899288128140042015074508046899564499095384942054937359584980472607072) (24681099597544292272578399373231584759119032373714653664494189037747530606585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24681099597544292272578399373231584759119032373714653664494189037747530606585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24681099597544292272578399373231584759119032373714653664494189037747530606585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4971188899288128140042015074508046899564499095384942054937359584980472607072 : Int) * 24681099597544292272578399373231584759119032373714653664494189037747530606585 = (4971188899288128140042015074508046899564499095384942054937359584980472607072 : Int) * 24681099597544292272578399373231584759119032373714653664494189037747530606585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH3)) = q11EdgeS001G022082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P07LogY ^ 2) 2 3 q11EdgeS001G022082P07LogH3 q11EdgeS001G022082P07LogH2 q11EdgeS001G022082P07LogH3_exact hBridge32
theorem q11EdgeS001G022082P07LogH1_exact : hsum (q11EdgeS001G022082P07LogY ^ 2) 1 5 = q11EdgeS001G022082P07LogH1 := by
  have hBridge1 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt2 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge6 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge8 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P07LogH1 = N3.frac (99366695276899157102358904393604113971870647755014558547986090198759895326568618478203423631105818561) (296337776304348320643018773793060972974014093475544407782536118091554464514591161207208477761189161955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P07LogH2 = N3.frac (4971188899288128140042015074508046899564499095384942054937359584980472607072) (24681099597544292272578399373231584759119032373714653664494189037747530606585) := rfl
  have hInt19 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24681099597544292272578399373231584759119032373714653664494189037747530606585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98779258768116106881006257931020324324671364491848135927512039363851488171530387069069492587063053985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39389404337942233961961 : Int) * (4971188899288128140042015074508046899564499095384942054937359584980472607072 : Int) * (98779258768116106881006257931020324324671364491848135927512039363851488171530387069069492587063053985 : Int) = (195812169594350073784215487527929882399761087722140873491350278302802385012743803044643681347588192 : Int) * 4002222768792051560830441 * 24681099597544292272578399373231584759119032373714653664494189037747530606585 := rfl
  have hBridge23 : ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH2) = N3.frac (195812169594350073784215487527929882399761087722140873491350278302802385012743803044643681347588192) (98779258768116106881006257931020324324671364491848135927512039363851488171530387069069492587063053985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98779258768116106881006257931020324324671364491848135927512039363851488171530387069069492587063053985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296337776304348320643018773793060972974014093475544407782536118091554464514591161207208477761189161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98779258768116106881006257931020324324671364491848135927512039363851488171530387069069492587063053985 + (195812169594350073784215487527929882399761087722140873491350278302802385012743803044643681347588192 : Int) * 3) * (296337776304348320643018773793060972974014093475544407782536118091554464514591161207208477761189161955 : Int) = (99366695276899157102358904393604113971870647755014558547986090198759895326568618478203423631105818561 : Int) * 3 * 98779258768116106881006257931020324324671364491848135927512039363851488171530387069069492587063053985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH2)) = N3.frac (99366695276899157102358904393604113971870647755014558547986090198759895326568618478203423631105818561) (296337776304348320643018773793060972974014093475544407782536118091554464514591161207208477761189161955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296337776304348320643018773793060972974014093475544407782536118091554464514591161207208477761189161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296337776304348320643018773793060972974014093475544407782536118091554464514591161207208477761189161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99366695276899157102358904393604113971870647755014558547986090198759895326568618478203423631105818561 : Int) * 296337776304348320643018773793060972974014093475544407782536118091554464514591161207208477761189161955 = (99366695276899157102358904393604113971870647755014558547986090198759895326568618478203423631105818561 : Int) * 296337776304348320643018773793060972974014093475544407782536118091554464514591161207208477761189161955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH2)) = q11EdgeS001G022082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P07LogY ^ 2) 1 4 q11EdgeS001G022082P07LogH2 q11EdgeS001G022082P07LogH1 q11EdgeS001G022082P07LogH2_exact hBridge32
theorem q11EdgeS001G022082P07LogH0_exact : hsum (q11EdgeS001G022082P07LogY ^ 2) 0 6 = q11EdgeS001G022082P07LogH0 := by
  have hBridge1 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt2 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge6 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge8 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P07LogH0 = N3.frac (396641263505485140094864107475693369442957502803517788040551815661070347857515109967006413050958220985097609976476486561610092) (395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P07LogH1 = N3.frac (99366695276899157102358904393604113971870647755014558547986090198759895326568618478203423631105818561) (296337776304348320643018773793060972974014093475544407782536118091554464514591161207208477761189161955) := rfl
  have hInt19 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (296337776304348320643018773793060972974014093475544407782536118091554464514591161207208477761189161955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39389404337942233961961 : Int) * (99366695276899157102358904393604113971870647755014558547986090198759895326568618478203423631105818561 : Int) * (395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385 : Int) = (1304664979328958583219008086802405081616805601060078147502998180498870182034501139385316890693058554700613275799790347252707 : Int) * 4002222768792051560830441 * 296337776304348320643018773793060972974014093475544407782536118091554464514591161207208477761189161955 := rfl
  have hBridge23 : ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH1) = N3.frac (1304664979328958583219008086802405081616805601060078147502998180498870182034501139385316890693058554700613275799790347252707) (395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385 + (1304664979328958583219008086802405081616805601060078147502998180498870182034501139385316890693058554700613275799790347252707 : Int) * 1) * (395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385 : Int) = (396641263505485140094864107475693369442957502803517788040551815661070347857515109967006413050958220985097609976476486561610092 : Int) * 1 * 395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH1)) = N3.frac (396641263505485140094864107475693369442957502803517788040551815661070347857515109967006413050958220985097609976476486561610092) (395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (396641263505485140094864107475693369442957502803517788040551815661070347857515109967006413050958220985097609976476486561610092 : Int) * 395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385 = (396641263505485140094864107475693369442957502803517788040551815661070347857515109967006413050958220985097609976476486561610092 : Int) * 395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P07LogY ^ 2) * q11EdgeS001G022082P07LogH1)) = q11EdgeS001G022082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P07LogY ^ 2) 0 5 q11EdgeS001G022082P07LogH1 q11EdgeS001G022082P07LogH0 q11EdgeS001G022082P07LogH1_exact hBridge32
theorem q11EdgeS001G022082P07LogP0_exact : (q11EdgeS001G022082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P07LogP0 := by
  have hBridge1 : q11EdgeS001G022082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082P07LogP1_exact : (q11EdgeS001G022082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P07LogP1 := by
  have hBridge1 : q11EdgeS001G022082P07LogP1 = N3.frac (39389404337942233961961) (4002222768792051560830441) := rfl
  have hBridge2 : q11EdgeS001G022082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt4 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge8 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge10 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39389404337942233961961 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 1 * 4002222768792051560830441 := rfl
  have hBridge15 : (q11EdgeS001G022082P07LogP0 * (q11EdgeS001G022082P07LogY ^ 2)) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39389404337942233961961 : Int) * 4002222768792051560830441 = (39389404337942233961961 : Int) * 4002222768792051560830441 := rfl
  have hBridge19 : (q11EdgeS001G022082P07LogP0 * (q11EdgeS001G022082P07LogY ^ 2)) = q11EdgeS001G022082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P07LogY ^ 2) 0 q11EdgeS001G022082P07LogP0 q11EdgeS001G022082P07LogP1 q11EdgeS001G022082P07LogP0_exact hBridge19
theorem q11EdgeS001G022082P07LogP2_exact : (q11EdgeS001G022082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P07LogP2 := by
  have hBridge1 : q11EdgeS001G022082P07LogP2 = N3.frac (1551525174097902478585358417688786723194965521) (16017787091037515404998401590375313779765552254481) := rfl
  have hBridge2 : q11EdgeS001G022082P07LogP1 = N3.frac (39389404337942233961961) (4002222768792051560830441) := rfl
  have hBridge3 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt4 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge8 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge10 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge9.trans hBridge8
  have hInt11 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16017787091037515404998401590375313779765552254481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39389404337942233961961 : Int) * (39389404337942233961961 : Int) * (16017787091037515404998401590375313779765552254481 : Int) = (1551525174097902478585358417688786723194965521 : Int) * 4002222768792051560830441 * 4002222768792051560830441 := rfl
  have hBridge15 : (q11EdgeS001G022082P07LogP1 * (q11EdgeS001G022082P07LogY ^ 2)) = N3.frac (1551525174097902478585358417688786723194965521) (16017787091037515404998401590375313779765552254481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16017787091037515404998401590375313779765552254481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16017787091037515404998401590375313779765552254481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1551525174097902478585358417688786723194965521 : Int) * 16017787091037515404998401590375313779765552254481 = (1551525174097902478585358417688786723194965521 : Int) * 16017787091037515404998401590375313779765552254481 := rfl
  have hBridge19 : (q11EdgeS001G022082P07LogP1 * (q11EdgeS001G022082P07LogY ^ 2)) = q11EdgeS001G022082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P07LogY ^ 2) 1 q11EdgeS001G022082P07LogP1 q11EdgeS001G022082P07LogP2 q11EdgeS001G022082P07LogP1_exact hBridge19
theorem q11EdgeS001G022082P07LogP3_exact : (q11EdgeS001G022082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P07LogP3 := by
  have hBridge1 : q11EdgeS001G022082P07LogP3 = N3.frac (61113652423038499664465663428907437491307920808321991556100620546681) (64106752201413746162541297073328791582127356814843256271413478020123456121) := rfl
  have hBridge2 : q11EdgeS001G022082P07LogP2 = N3.frac (1551525174097902478585358417688786723194965521) (16017787091037515404998401590375313779765552254481) := rfl
  have hBridge3 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt4 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge8 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge10 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge9.trans hBridge8
  have hInt11 : (16017787091037515404998401590375313779765552254481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64106752201413746162541297073328791582127356814843256271413478020123456121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1551525174097902478585358417688786723194965521 : Int) * (39389404337942233961961 : Int) * (64106752201413746162541297073328791582127356814843256271413478020123456121 : Int) = (61113652423038499664465663428907437491307920808321991556100620546681 : Int) * 16017787091037515404998401590375313779765552254481 * 4002222768792051560830441 := rfl
  have hBridge15 : (q11EdgeS001G022082P07LogP2 * (q11EdgeS001G022082P07LogY ^ 2)) = N3.frac (61113652423038499664465663428907437491307920808321991556100620546681) (64106752201413746162541297073328791582127356814843256271413478020123456121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64106752201413746162541297073328791582127356814843256271413478020123456121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64106752201413746162541297073328791582127356814843256271413478020123456121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61113652423038499664465663428907437491307920808321991556100620546681 : Int) * 64106752201413746162541297073328791582127356814843256271413478020123456121 = (61113652423038499664465663428907437491307920808321991556100620546681 : Int) * 64106752201413746162541297073328791582127356814843256271413478020123456121 := rfl
  have hBridge19 : (q11EdgeS001G022082P07LogP2 * (q11EdgeS001G022082P07LogY ^ 2)) = q11EdgeS001G022082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P07LogY ^ 2) 2 q11EdgeS001G022082P07LogP2 q11EdgeS001G022082P07LogP3 q11EdgeS001G022082P07LogP2_exact hBridge19
theorem q11EdgeS001G022082P07LogP4_exact : (q11EdgeS001G022082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P07LogP4 := by
  have hBridge1 : q11EdgeS001G022082P07LogP4 = N3.frac (2407230365859526596253943881027075560670344414974745812615393625533938567653166920378801441) (256569503293808069820795475145507335908237310368436716694836465880133735510468537841738941784579361) := rfl
  have hBridge2 : q11EdgeS001G022082P07LogP3 = N3.frac (61113652423038499664465663428907437491307920808321991556100620546681) (64106752201413746162541297073328791582127356814843256271413478020123456121) := rfl
  have hBridge3 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt4 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge8 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge10 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge9.trans hBridge8
  have hInt11 : (64106752201413746162541297073328791582127356814843256271413478020123456121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (256569503293808069820795475145507335908237310368436716694836465880133735510468537841738941784579361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61113652423038499664465663428907437491307920808321991556100620546681 : Int) * (39389404337942233961961 : Int) * (256569503293808069820795475145507335908237310368436716694836465880133735510468537841738941784579361 : Int) = (2407230365859526596253943881027075560670344414974745812615393625533938567653166920378801441 : Int) * 64106752201413746162541297073328791582127356814843256271413478020123456121 * 4002222768792051560830441 := rfl
  have hBridge15 : (q11EdgeS001G022082P07LogP3 * (q11EdgeS001G022082P07LogY ^ 2)) = N3.frac (2407230365859526596253943881027075560670344414974745812615393625533938567653166920378801441) (256569503293808069820795475145507335908237310368436716694836465880133735510468537841738941784579361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (256569503293808069820795475145507335908237310368436716694836465880133735510468537841738941784579361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (256569503293808069820795475145507335908237310368436716694836465880133735510468537841738941784579361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2407230365859526596253943881027075560670344414974745812615393625533938567653166920378801441 : Int) * 256569503293808069820795475145507335908237310368436716694836465880133735510468537841738941784579361 = (2407230365859526596253943881027075560670344414974745812615393625533938567653166920378801441 : Int) * 256569503293808069820795475145507335908237310368436716694836465880133735510468537841738941784579361 := rfl
  have hBridge19 : (q11EdgeS001G022082P07LogP3 * (q11EdgeS001G022082P07LogY ^ 2)) = q11EdgeS001G022082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P07LogY ^ 2) 3 q11EdgeS001G022082P07LogP3 q11EdgeS001G022082P07LogP4 q11EdgeS001G022082P07LogP3_exact hBridge19
theorem q11EdgeS001G022082P07LogP5_exact : (q11EdgeS001G022082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P07LogP5 := by
  have hBridge1 : q11EdgeS001G022082P07LogP5 = N3.frac (94819370215413507848228594356646708467787065149933714504065458431348170588693607956022320068084632729669965985801) (1026848307860145926004272985425690816522962849876513532189737188261224617338910672279535314701987434884148043378381029128201) := rfl
  have hBridge2 : q11EdgeS001G022082P07LogP4 = N3.frac (2407230365859526596253943881027075560670344414974745812615393625533938567653166920378801441) (256569503293808069820795475145507335908237310368436716694836465880133735510468537841738941784579361) := rfl
  have hBridge3 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt4 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge8 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge10 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge9.trans hBridge8
  have hInt11 : (256569503293808069820795475145507335908237310368436716694836465880133735510468537841738941784579361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1026848307860145926004272985425690816522962849876513532189737188261224617338910672279535314701987434884148043378381029128201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2407230365859526596253943881027075560670344414974745812615393625533938567653166920378801441 : Int) * (39389404337942233961961 : Int) * (1026848307860145926004272985425690816522962849876513532189737188261224617338910672279535314701987434884148043378381029128201 : Int) = (94819370215413507848228594356646708467787065149933714504065458431348170588693607956022320068084632729669965985801 : Int) * 256569503293808069820795475145507335908237310368436716694836465880133735510468537841738941784579361 * 4002222768792051560830441 := rfl
  have hBridge15 : (q11EdgeS001G022082P07LogP4 * (q11EdgeS001G022082P07LogY ^ 2)) = N3.frac (94819370215413507848228594356646708467787065149933714504065458431348170588693607956022320068084632729669965985801) (1026848307860145926004272985425690816522962849876513532189737188261224617338910672279535314701987434884148043378381029128201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1026848307860145926004272985425690816522962849876513532189737188261224617338910672279535314701987434884148043378381029128201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1026848307860145926004272985425690816522962849876513532189737188261224617338910672279535314701987434884148043378381029128201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94819370215413507848228594356646708467787065149933714504065458431348170588693607956022320068084632729669965985801 : Int) * 1026848307860145926004272985425690816522962849876513532189737188261224617338910672279535314701987434884148043378381029128201 = (94819370215413507848228594356646708467787065149933714504065458431348170588693607956022320068084632729669965985801 : Int) * 1026848307860145926004272985425690816522962849876513532189737188261224617338910672279535314701987434884148043378381029128201 := rfl
  have hBridge19 : (q11EdgeS001G022082P07LogP4 * (q11EdgeS001G022082P07LogY ^ 2)) = q11EdgeS001G022082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P07LogY ^ 2) 4 q11EdgeS001G022082P07LogP4 q11EdgeS001G022082P07LogP5 q11EdgeS001G022082P07LogP4_exact hBridge19
theorem q11EdgeS001G022082P07LogP6_exact : (q11EdgeS001G022082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P07LogP6 := by
  have hBridge1 : q11EdgeS001G022082P07LogP6 = N3.frac (3734878512483959481154114839848866979634099602783253343487286244781333894482760783283537351334133549413012929545288896145686383300115761) (4109675677813466189833470385705048385725902650188531055420751213341668825213370050945869576087536266426544410668429218197578382766951162253812366641) := rfl
  have hBridge2 : q11EdgeS001G022082P07LogP5 = N3.frac (94819370215413507848228594356646708467787065149933714504065458431348170588693607956022320068084632729669965985801) (1026848307860145926004272985425690816522962849876513532189737188261224617338910672279535314701987434884148043378381029128201) := rfl
  have hBridge3 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hInt4 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge8 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge10 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge9.trans hBridge8
  have hInt11 : (1026848307860145926004272985425690816522962849876513532189737188261224617338910672279535314701987434884148043378381029128201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4109675677813466189833470385705048385725902650188531055420751213341668825213370050945869576087536266426544410668429218197578382766951162253812366641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94819370215413507848228594356646708467787065149933714504065458431348170588693607956022320068084632729669965985801 : Int) * (39389404337942233961961 : Int) * (4109675677813466189833470385705048385725902650188531055420751213341668825213370050945869576087536266426544410668429218197578382766951162253812366641 : Int) = (3734878512483959481154114839848866979634099602783253343487286244781333894482760783283537351334133549413012929545288896145686383300115761 : Int) * 1026848307860145926004272985425690816522962849876513532189737188261224617338910672279535314701987434884148043378381029128201 * 4002222768792051560830441 := rfl
  have hBridge15 : (q11EdgeS001G022082P07LogP5 * (q11EdgeS001G022082P07LogY ^ 2)) = N3.frac (3734878512483959481154114839848866979634099602783253343487286244781333894482760783283537351334133549413012929545288896145686383300115761) (4109675677813466189833470385705048385725902650188531055420751213341668825213370050945869576087536266426544410668429218197578382766951162253812366641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4109675677813466189833470385705048385725902650188531055420751213341668825213370050945869576087536266426544410668429218197578382766951162253812366641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4109675677813466189833470385705048385725902650188531055420751213341668825213370050945869576087536266426544410668429218197578382766951162253812366641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3734878512483959481154114839848866979634099602783253343487286244781333894482760783283537351334133549413012929545288896145686383300115761 : Int) * 4109675677813466189833470385705048385725902650188531055420751213341668825213370050945869576087536266426544410668429218197578382766951162253812366641 = (3734878512483959481154114839848866979634099602783253343487286244781333894482760783283537351334133549413012929545288896145686383300115761 : Int) * 4109675677813466189833470385705048385725902650188531055420751213341668825213370050945869576087536266426544410668429218197578382766951162253812366641 := rfl
  have hBridge19 : (q11EdgeS001G022082P07LogP5 * (q11EdgeS001G022082P07LogY ^ 2)) = q11EdgeS001G022082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P07LogY ^ 2) 5 q11EdgeS001G022082P07LogP5 q11EdgeS001G022082P07LogP6 q11EdgeS001G022082P07LogP5_exact hBridge19
def q11EdgeS001G022082P07LogPositive : QI := ⟨((271623282155 : Rat) / 549755813888), ((543246564313 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082P07LogPositive_exact : logPos q11EdgeS001G022082P07LogArgument q11EdgeS001G022082P07LogK = q11EdgeS001G022082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082P07LogArgument q11EdgeS001G022082P07LogK q11EdgeS001G022082P07LogDown q11EdgeS001G022082P07LogUp q11EdgeS001G022082P07LogY q11EdgeS001G022082P07LogH0 q11EdgeS001G022082P07LogP6 q11EdgeS001G022082P07LogPositive
    q11EdgeS001G022082P07LogDown_exact q11EdgeS001G022082P07LogUp_exact q11EdgeS001G022082P07LogY_exact q11EdgeS001G022082P07LogH0_exact q11EdgeS001G022082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P07LogDown = N3.frac (901043987245) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082P07LogUp = N3.frac (450521993623) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G022082P07LogY = N3.frac (-198467640531) (2000555615021) := rfl
  have hBridge7 : q11EdgeS001G022082P07LogH0 = N3.frac (396641263505485140094864107475693369442957502803517788040551815661070347857515109967006413050958220985097609976476486561610092) (395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385) := rfl
  have hBridge8 : q11EdgeS001G022082P07LogP6 = N3.frac (3734878512483959481154114839848866979634099602783253343487286244781333894482760783283537351334133549413012929545288896145686383300115761) (4109675677813466189833470385705048385725902650188531055420751213341668825213370050945869576087536266426544410668429218197578382766951162253812366641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (901043987245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 901043987244 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2000555615021 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2000555615020 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-198467640531 : Int) * 1 < (0 : Int) * 2000555615021 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198467640530 rfl
  have hBridge16 : q11EdgeS001G022082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G022082P07LogY) = N3.frac (198467640531) (2000555615021) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-198467640531) (2000555615021))
  have hInt18 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-198467640531 : Int) * (396641263505485140094864107475693369442957502803517788040551815661070347857515109967006413050958220985097609976476486561610092 : Int) * (790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085 : Int) = (-78720455705168273731109664921780061466585069375917993079096488601500685929288434851832764055569283187569613164758574700883483923637838852 : Int) * 2000555615021 * 395336598526156181511645099388890964361340697202457709893048817480571477675480608827621096160265162430396996700676696214357385 := rfl
  have hBridge22 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogH0) = N3.frac (-78720455705168273731109664921780061466585069375917993079096488601500685929288434851832764055569283187569613164758574700883483923637838852) (790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78720455705168273731109664921780061466585069375917993079096488601500685929288434851832764055569283187569613164758574700883483923637838852 : Int) * (790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085 : Int) = (-157440911410336547462219329843560122933170138751835986158192977203001371858576869703665528111138566375139226329517149401766967847275677704 : Int) * 1 * 790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogH0)) = N3.frac (-157440911410336547462219329843560122933170138751835986158192977203001371858576869703665528111138566375139226329517149401766967847275677704) (790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4109675677813466189833470385705048385725902650188531055420751213341668825213370050945869576087536266426544410668429218197578382766951162253812366641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8221634753164963897918087885044953160010446413878290567177819179532574257231236073822076212569453670413597667404549408319262626629192530115746359647421298914461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198467640531 : Int) * (3734878512483959481154114839848866979634099602783253343487286244781333894482760783283537351334133549413012929545288896145686383300115761 : Int) * (8221634753164963897918087885044953160010446413878290567177819179532574257231236073822076212569453670413597667404549408319262626629192530115746359647421298914461 : Int) = (741252526042622466209264133046617566081656177875036611681938596397962650068890851313181084894694670555248976154649625924787876527068856344835509091 : Int) * 2000555615021 * 4109675677813466189833470385705048385725902650188531055420751213341668825213370050945869576087536266426544410668429218197578382766951162253812366641 := rfl
  have hBridge32 : ((-q11EdgeS001G022082P07LogY) * q11EdgeS001G022082P07LogP6) = N3.frac (741252526042622466209264133046617566081656177875036611681938596397962650068890851313181084894694670555248976154649625924787876527068856344835509091) (8221634753164963897918087885044953160010446413878290567177819179532574257231236073822076212569453670413597667404549408319262626629192530115746359647421298914461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2000555615021 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-198467640531 : Int) * (-198467640531 : Int) * (4002222768792051560830441 : Int) = (39389404337942233961961 : Int) * 2000555615021 * 2000555615021 := rfl
  have hBridge37 : (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) = N3.frac (39389404337942233961961) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G022082P07LogY ^ 2) = (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogY) := pow_two q11EdgeS001G022082P07LogY
  have hBridge39 : (q11EdgeS001G022082P07LogY ^ 2) = N3.frac (39389404337942233961961) (4002222768792051560830441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4002222768792051560830441 - (39389404337942233961961 : Int) * 1) * (4002222768792051560830441 : Int) = (3962833364454109326868480 : Int) * 1 * 4002222768792051560830441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G022082P07LogY ^ 2)) = N3.frac (3962833364454109326868480) (4002222768792051560830441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8221634753164963897918087885044953160010446413878290567177819179532574257231236073822076212569453670413597667404549408319262626629192530115746359647421298914461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4002222768792051560830441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8140718393851702720589842591855179250990251293128301546702939911938417590435046185438520570977947287254522025962393398548143931202958504821884711938354661294080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3962833364454109326868480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (741252526042622466209264133046617566081656177875036611681938596397962650068890851313181084894694670555248976154649625924787876527068856344835509091 : Int) * 4002222768792051560830441 * (8140718393851702720589842591855179250990251293128301546702939911938417590435046185438520570977947287254522025962393398548143931202958504821884711938354661294080 : Int) = (741252526042622466209264133046617566081656177875036611681938596397962650068890851313181084894694670555248976154649625924787876527068856344835509091 : Int) * 8221634753164963897918087885044953160010446413878290567177819179532574257231236073822076212569453670413597667404549408319262626629192530115746359647421298914461 * (3962833364454109326868480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G022082P07LogY) * q11EdgeS001G022082P07LogP6) / ((1 : Rat) - (q11EdgeS001G022082P07LogY ^ 2))) = N3.frac (741252526042622466209264133046617566081656177875036611681938596397962650068890851313181084894694670555248976154649625924787876527068856344835509091) (8140718393851702720589842591855179250990251293128301546702939911938417590435046185438520570977947287254522025962393398548143931202958504821884711938354661294080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8140718393851702720589842591855179250990251293128301546702939911938417590435046185438520570977947287254522025962393398548143931202958504821884711938354661294080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4070359196925851360294921295927589625495125646564150773351469955969208795217523092719260285488973643627261012981196699274071965601479252410942355969177330647040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (741252526042622466209264133046617566081656177875036611681938596397962650068890851313181084894694670555248976154649625924787876527068856344835509091 : Int) * (4070359196925851360294921295927589625495125646564150773351469955969208795217523092719260285488973643627261012981196699274071965601479252410942355969177330647040 : Int) = (741252526042622466209264133046617566081656177875036611681938596397962650068890851313181084894694670555248976154649625924787876527068856344835509091 : Int) * 1 * 8140718393851702720589842591855179250990251293128301546702939911938417590435046185438520570977947287254522025962393398548143931202958504821884711938354661294080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G022082P07LogY) * q11EdgeS001G022082P07LogP6) / ((1 : Rat) - (q11EdgeS001G022082P07LogY ^ 2)))) = N3.frac (741252526042622466209264133046617566081656177875036611681938596397962650068890851313181084894694670555248976154649625924787876527068856344835509091) (4070359196925851360294921295927589625495125646564150773351469955969208795217523092719260285488973643627261012981196699274071965601479252410942355969177330647040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G022082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G022082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G022082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G022082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((450521993623 : Int) * 1099511627776 - (901043987245 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G022082P07LogUp - q11EdgeS001G022082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901043987245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (901043987245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (901043987245 : Int) = (1 : Int) * 1099511627776 * (901043987245 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G022082P07LogUp - q11EdgeS001G022082P07LogDown) / q11EdgeS001G022082P07LogDown) = N3.frac (1) (901043987245) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4070359196925851360294921295927589625495125646564150773351469955969208795217523092719260285488973643627261012981196699274071965601479252410942355969177330647040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (313417658163290554742708939786424401163124674785439609548063186609629077231749278139383041982650970559299097999552145844103541351313902435642561409626654459822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157440911410336547462219329843560122933170138751835986158192977203001371858576869703665528111138566375139226329517149401766967847275677704 : Int) * 4070359196925851360294921295927589625495125646564150773351469955969208795217523092719260285488973643627261012981196699274071965601479252410942355969177330647040 - (741252526042622466209264133046617566081656177875036611681938596397962650068890851313181084894694670555248976154649625924787876527068856344835509091 : Int) * 790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085) * (313417658163290554742708939786424401163124674785439609548063186609629077231749278139383041982650970559299097999552145844103541351313902435642561409626654459822080 : Int) = (-62391209666751611549901303083164660416137308010836196777741541324157718957242129505395593490306917279412180646326771872127326285319815366668456444974417141836999 : Int) * 790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085 * 4070359196925851360294921295927589625495125646564150773351469955969208795217523092719260285488973643627261012981196699274071965601479252410942355969177330647040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P07LogY) * q11EdgeS001G022082P07LogP6) / ((1 : Rat) - (q11EdgeS001G022082P07LogY ^ 2))))) = N3.frac (-62391209666751611549901303083164660416137308010836196777741541324157718957242129505395593490306917279412180646326771872127326285319815366668456444974417141836999) (313417658163290554742708939786424401163124674785439609548063186609629077231749278139383041982650970559299097999552145844103541351313902435642561409626654459822080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G022082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (313417658163290554742708939786424401163124674785439609548063186609629077231749278139383041982650970559299097999552145844103541351313902435642561409626654459822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29889837089852385973235029200212898365318744162124596552664106999361903880286147893846801946892830902032766151385511955652574668055906528057342663729348608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62391209666751611549901303083164660416137308010836196777741541324157718957242129505395593490306917279412180646326771872127326285319815366668456444974417141836999 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 313417658163290554742708939786424401163124674785439609548063186609629077231749278139383041982650970559299097999552145844103541351313902435642561409626654459822080) * (29889837089852385973235029200212898365318744162124596552664106999361903880286147893846801946892830902032766151385511955652574668055906528057342663729348608000000000000000000000 : Int) = (14767966883357426029933766334234709705996772147223773417861939543807825596918378252609772526141399706314774586138585115305900102849929190477298153200602267031757332581521757161 : Int) * 313417658163290554742708939786424401163124674785439609548063186609629077231749278139383041982650970559299097999552145844103541351313902435642561409626654459822080 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P07LogY) * q11EdgeS001G022082P07LogP6) / ((1 : Rat) - (q11EdgeS001G022082P07LogY ^ 2))))) + ((q11EdgeS001G022082P07LogK : Rat) * L2.lo)) = N3.frac (14767966883357426029933766334234709705996772147223773417861939543807825596918378252609772526141399706314774586138585115305900102849929190477298153200602267031757332581521757161) (29889837089852385973235029200212898365318744162124596552664106999361903880286147893846801946892830902032766151385511955652574668055906528057342663729348608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4070359196925851360294921295927589625495125646564150773351469955969208795217523092719260285488973643627261012981196699274071965601479252410942355969177330647040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (62683531632658110948541787957284880232624934957087921909612637321925815446349855627876608396530194111859819599910429168820708270262780487128512281925330891964416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157440911410336547462219329843560122933170138751835986158192977203001371858576869703665528111138566375139226329517149401766967847275677704 : Int) * 4070359196925851360294921295927589625495125646564150773351469955969208795217523092719260285488973643627261012981196699274071965601479252410942355969177330647040 + (741252526042622466209264133046617566081656177875036611681938596397962650068890851313181084894694670555248976154649625924787876527068856344835509091 : Int) * 790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085) * (62683531632658110948541787957284880232624934957087921909612637321925815446349855627876608396530194111859819599910429168820708270262780487128512281925330891964416 : Int) = (-12478241933327491732178147844673686747929625781131924345269757137191740082679368651456996859840937478467679533412252705959902048585479606736657568219462494687397 : Int) * 790892852004804541859130071281423434463011730967979717967831473187621448239621880844901043801253453608383326839713575841996120798968280085 * 4070359196925851360294921295927589625495125646564150773351469955969208795217523092719260285488973643627261012981196699274071965601479252410942355969177330647040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P07LogY) * q11EdgeS001G022082P07LogP6) / ((1 : Rat) - (q11EdgeS001G022082P07LogY ^ 2))))) = N3.frac (-12478241933327491732178147844673686747929625781131924345269757137191740082679368651456996859840937478467679533412252705959902048585479606736657568219462494687397) (62683531632658110948541787957284880232624934957087921909612637321925815446349855627876608396530194111859819599910429168820708270262780487128512281925330891964416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (62683531632658110948541787957284880232624934957087921909612637321925815446349855627876608396530194111859819599910429168820708270262780487128512281925330891964416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901043987245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (313417658163290554742708939786424401163124674785439609548063186609629077231749278139383041982650970559299097999552145844103541351313902435642561409626654459822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12478241933327491732178147844673686747929625781131924345269757137191740082679368651456996859840937478467679533412252705959902048585479606736657568219462494687397 : Int) * 901043987245 + (1 : Int) * 62683531632658110948541787957284880232624934957087921909612637321925815446349855627876608396530194111859819599910429168820708270262780487128512281925330891964416) * (313417658163290554742708939786424401163124674785439609548063186609629077231749278139383041982650970559299097999552145844103541351313902435642561409626654459822080 : Int) = (-62391209666289620306049056940651533726063349389412926332436790978823914902241096954081929425642077847994574603298825428786185561481142519858987383778252699980601 : Int) * 62683531632658110948541787957284880232624934957087921909612637321925815446349855627876608396530194111859819599910429168820708270262780487128512281925330891964416 * 901043987245 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P07LogY) * q11EdgeS001G022082P07LogP6) / ((1 : Rat) - (q11EdgeS001G022082P07LogY ^ 2))))) + ((q11EdgeS001G022082P07LogUp - q11EdgeS001G022082P07LogDown) / q11EdgeS001G022082P07LogDown)) = N3.frac (-62391209666289620306049056940651533726063349389412926332436790978823914902241096954081929425642077847994574603298825428786185561481142519858987383778252699980601) (313417658163290554742708939786424401163124674785439609548063186609629077231749278139383041982650970559299097999552145844103541351313902435642561409626654459822080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G022082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (313417658163290554742708939786424401163124674785439609548063186609629077231749278139383041982650970559299097999552145844103541351313902435642561409626654459822080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29889837089852385973235029200212898365318744162124596552664106999361903880286147893846801946892830902032766151385511955652574668055906528057342663729348608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62391209666289620306049056940651533726063349389412926332436790978823914902241096954081929425642077847994574603298825428786185561481142519858987383778252699980601 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 313417658163290554742708939786424401163124674785439609548063186609629077231749278139383041982650970559299097999552145844103541351313902435642561409626654459822080) * (29889837089852385973235029200212898365318744162124596552664106999361903880286147893846801946892830902032766151385511955652574668055906528057342663729348608000000000000000000000 : Int) = (14767966883401484948330302570108544053227365595978054924063480969524153613633341759110330725251105508236331925331032531029742706708707666491776131196234280762001068983044074519 : Int) * 313417658163290554742708939786424401163124674785439609548063186609629077231749278139383041982650970559299097999552145844103541351313902435642561409626654459822080 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P07LogY) * q11EdgeS001G022082P07LogP6) / ((1 : Rat) - (q11EdgeS001G022082P07LogY ^ 2))))) + ((q11EdgeS001G022082P07LogUp - q11EdgeS001G022082P07LogDown) / q11EdgeS001G022082P07LogDown)) + ((q11EdgeS001G022082P07LogK : Rat) * L2.hi)) = N3.frac (14767966883401484948330302570108544053227365595978054924063480969524153613633341759110330725251105508236331925331032531029742706708707666491776131196234280762001068983044074519) (29889837089852385973235029200212898365318744162124596552664106999361903880286147893846801946892830902032766151385511955652574668055906528057342663729348608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29889837089852385973235029200212898365318744162124596552664106999361903880286147893846801946892830902032766151385511955652574668055906528057342663729348608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543246564310 : Int) * 29889837089852385973235029200212898365318744162124596552664106999361903880286147893846801946892830902032766151385511955652574668055906528057342663729348608000000000000000000000 ≤ (14767966883357426029933766334234709705996772147223773417861939543807825596918378252609772526141399706314774586138585115305900102849929190477298153200602267031757332581521757161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14467573174023494462649986572714308077733122618734076591067538128937538920231763212264436134107744657911730232824601834261532498380030060720539877362344152532787435250894503936 rfl
  have hInt115 : (14767966883357426029933766334234709705996772147223773417861939543807825596918378252609772526141399706314774586138585115305900102849929190477298153200602267031757332581521757161 : Int) * 1099511627776 < ((543246564310 : Int)+1) * 29889837089852385973235029200212898365318744162124596552664106999361903880286147893846801946892830902032766151385511955652574668055906528057342663729348608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15422263915828891510585042627498590287585621543390519961596568870424364960054384681582365812785086244121035918560910121391042169675876467336802786367004455467212564749105496063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P07LogY) * q11EdgeS001G022082P07LogP6) / ((1 : Rat) - (q11EdgeS001G022082P07LogY ^ 2))))) + ((q11EdgeS001G022082P07LogK : Rat) * L2.lo))) = N3.frac (543246564310) 1099511627776 := root129_rdn_cert (543246564310 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29889837089852385973235029200212898365318744162124596552664106999361903880286147893846801946892830902032766151385511955652574668055906528057342663729348608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543246564313 : Int)-1) * 29889837089852385973235029200212898365318744162124596552664106999361903880286147893846801946892830902032766151385511955652574668055906528057342663729348608000000000000000000000 < (14767966883401484948330302570108544053227365595978054924063480969524153613633341759110330725251105508236331925331032531029742706708707666491776131196234280762001068983044074519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3131192078544231061987417062376711813397332627474735195394928610036992408524970380306572511565021534253417317860336585340244151939471533488319784340719308598855317937134239743 rfl
  have hInt119 : (14767966883401484948330302570108544053227365595978054924063480969524153613633341759110330725251105508236331925331032531029742706708707666491776131196234280762001068983044074519 : Int) * 1099511627776 ≤ (543246564313 : Int) * 29889837089852385973235029200212898365318744162124596552664106999361903880286147893846801946892830902032766151385511955652574668055906528057342663729348608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26758645011308154911247612137836186551921411534649861357269178389324911471761177513540229435327809367779348833525175370312330516116434994569022879388629299401144682062865760256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P07LogY) * q11EdgeS001G022082P07LogP6) / ((1 : Rat) - (q11EdgeS001G022082P07LogY ^ 2))))) + ((q11EdgeS001G022082P07LogUp - q11EdgeS001G022082P07LogDown) / q11EdgeS001G022082P07LogDown)) + ((q11EdgeS001G022082P07LogK : Rat) * L2.hi))) = N3.frac (543246564313) 1099511627776 := root129_rup_cert (543246564313 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G022082P07LogPositive.lo = N3.frac (271623282155) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G022082P07LogPositive.hi = N3.frac (543246564313) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543246564310 : Int) * 549755813888 = (271623282155 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P07LogY) * q11EdgeS001G022082P07LogP6) / ((1 : Rat) - (q11EdgeS001G022082P07LogY ^ 2))))) + ((q11EdgeS001G022082P07LogK : Rat) * L2.lo))) = q11EdgeS001G022082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543246564313 : Int) * 1099511627776 = (543246564313 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G022082P07LogY * q11EdgeS001G022082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P07LogY) * q11EdgeS001G022082P07LogP6) / ((1 : Rat) - (q11EdgeS001G022082P07LogY ^ 2))))) + ((q11EdgeS001G022082P07LogUp - q11EdgeS001G022082P07LogDown) / q11EdgeS001G022082P07LogDown)) + ((q11EdgeS001G022082P07LogK : Rat) * L2.hi))) = q11EdgeS001G022082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G022082P07LogValue : QI := ⟨((271623282155 : Rat) / 549755813888), ((543246564313 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G022082P07LogValue_exact : logI q11EdgeS001G022082P07LogArgument = q11EdgeS001G022082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082P07LogArgument q11EdgeS001G022082P07LogK q11EdgeS001G022082P07LogPositive q11EdgeS001G022082P07LogValue q11EdgeS001G022082P07LogK_exact q11EdgeS001G022082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P07LogArgument = N3.frac (2512424195347064552507539193463184597049) (1532910521457695754716553037448344140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1532910521457695754716553037448344140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1532910521457695754716553037448344140624 rfl
  have hInt7 : (0 : Int) * 1532910521457695754716553037448344140625 < (2512424195347064552507539193463184597049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2512424195347064552507539193463184597048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P07LogPositive.lo = N3.frac (271623282155) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G022082P07LogPositive.hi = N3.frac (543246564313) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G022082P07LogValue.lo = N3.frac (271623282155) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G022082P07LogValue.hi = N3.frac (543246564313) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (271623282155 : Int) * 549755813888 = (271623282155 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G022082P07LogPositive.lo = q11EdgeS001G022082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (543246564313 : Int) * 1099511627776 = (543246564313 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G022082P07LogPositive.hi = q11EdgeS001G022082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082P07AtanMagnitude : Rat := ((49940045461555310507 : Rat) / 4291393089062500000)
def q11EdgeS001G022082P07AtanReduced : Rat := ((4291393089062500000 : Rat) / 49940045461555310507)
def q11EdgeS001G022082P07AtanRatio : Rat := ((4291393089062500000 : Rat) / 49940045461555310507)
def q11EdgeS001G022082P07AtanDown : Rat := ((94482024539 : Rat) / 1099511627776)
def q11EdgeS001G022082P07AtanUp : Rat := ((23620506135 : Rat) / 274877906944)
def q11EdgeS001G022082P07AtanIndex : Nat := 0
theorem q11EdgeS001G022082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082P07AtanArgument = q11EdgeS001G022082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082P07AtanArgument = N3.frac (49940045461555310507) (4291393089062500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4291393089062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4291393089062499999 rfl
  have hInt5 : (0 : Int) * 4291393089062500000 ≤ (49940045461555310507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49940045461555310507 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082P07AtanMagnitude = N3.frac (49940045461555310507) (4291393089062500000) := rfl
  have hInt8 : (4291393089062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4291393089062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49940045461555310507 : Int) * 4291393089062500000 = (49940045461555310507 : Int) * 4291393089062500000 := rfl
  have hBridge11 : q11EdgeS001G022082P07AtanArgument = q11EdgeS001G022082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082P07AtanMagnitude = q11EdgeS001G022082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G022082P07AtanMagnitude = N3.frac (49940045461555310507) (4291393089062500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4291393089062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4291393089062499999 rfl
  have hInt5 : (1 : Int) * 4291393089062500000 < (49940045461555310507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45648652372492810506 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4291393089062500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49940045461555310507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49940045461555310507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4291393089062500000 * (49940045461555310507 : Int) = (4291393089062500000 : Int) * 1 * (49940045461555310507 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082P07AtanMagnitude) = N3.frac (4291393089062500000) (49940045461555310507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082P07AtanReduced = N3.frac (4291393089062500000) (49940045461555310507) := rfl
  have hInt14 : (49940045461555310507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (49940045461555310507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4291393089062500000 : Int) * 49940045461555310507 = (4291393089062500000 : Int) * 49940045461555310507 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082P07AtanMagnitude) = q11EdgeS001G022082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082P07AtanIndex_exact : atIdx q11EdgeS001G022082P07AtanReduced = q11EdgeS001G022082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G022082P07AtanReduced = N3.frac (4291393089062500000) (49940045461555310507) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (49940045461555310507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49940045461555310506 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4291393089062500000 : Int) * 8 < (1 : Int) * 49940045461555310507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15608900749055310506 rfl
  have hBridge13 : q11EdgeS001G022082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082P07AtanIndex]
theorem q11EdgeS001G022082P07AtanRatio_exact : (q11EdgeS001G022082P07AtanReduced - (q11EdgeS001G022082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082P07AtanReduced * ((q11EdgeS001G022082P07AtanIndex : Rat) / 4)) = q11EdgeS001G022082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G022082P07AtanReduced = N3.frac (4291393089062500000) (49940045461555310507) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49940045461555310507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49940045461555310507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4291393089062500000 : Int) * 1 - (0 : Int) * 49940045461555310507) * (49940045461555310507 : Int) = (4291393089062500000 : Int) * 49940045461555310507 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082P07AtanReduced - ((q11EdgeS001G022082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (4291393089062500000) (49940045461555310507) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49940045461555310507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4291393089062500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 49940045461555310507 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082P07AtanReduced * ((q11EdgeS001G022082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082P07AtanReduced * ((q11EdgeS001G022082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49940045461555310507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49940045461555310507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4291393089062500000 : Int) * 1 * (49940045461555310507 : Int) = (4291393089062500000 : Int) * 49940045461555310507 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P07AtanReduced - ((q11EdgeS001G022082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P07AtanReduced * ((q11EdgeS001G022082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4291393089062500000) (49940045461555310507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082P07AtanRatio = N3.frac (4291393089062500000) (49940045461555310507) := rfl
  have hInt35 : (49940045461555310507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49940045461555310507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4291393089062500000 : Int) * 49940045461555310507 = (4291393089062500000 : Int) * 49940045461555310507 := rfl
  have hBridge38 : ((q11EdgeS001G022082P07AtanReduced - ((q11EdgeS001G022082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P07AtanReduced * ((q11EdgeS001G022082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082P07AtanDown_exact : rdn q11EdgeS001G022082P07AtanRatio = q11EdgeS001G022082P07AtanDown := by
  have hBridge1 : q11EdgeS001G022082P07AtanRatio = N3.frac (4291393089062500000) (49940045461555310507) := rfl
  have hInt2 : 0 < (49940045461555310507 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94482024539 : Int) * 49940045461555310507 ≤ (4291393089062500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4341888371861468727 rfl
  have hInt4 : (4291393089062500000 : Int) * 1099511627776 < ((94482024539 : Int)+1) * 49940045461555310507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45598157089693841779 rfl
  have hBridge5 : (rdn q11EdgeS001G022082P07AtanRatio) = N3.frac (94482024539) 1099511627776 := root129_rdn_cert (94482024539 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94482024539 : Int) * 1099511627776 = (94482024539 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082P07AtanRatio) = q11EdgeS001G022082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082P07AtanUp_exact : rup q11EdgeS001G022082P07AtanRatio = q11EdgeS001G022082P07AtanUp := by
  have hBridge1 : q11EdgeS001G022082P07AtanRatio = N3.frac (4291393089062500000) (49940045461555310507) := rfl
  have hInt2 : 0 < (49940045461555310507 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94482024540 : Int)-1) * 49940045461555310507 < (4291393089062500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4341888371861468726 rfl
  have hInt4 : (4291393089062500000 : Int) * 1099511627776 ≤ (94482024540 : Int) * 49940045461555310507 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45598157089693841780 rfl
  have hBridge5 : (rup q11EdgeS001G022082P07AtanRatio) = N3.frac (94482024540) 1099511627776 := root129_rup_cert (94482024540 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P07AtanUp = N3.frac (23620506135) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94482024540 : Int) * 274877906944 = (23620506135 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082P07AtanRatio) = q11EdgeS001G022082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082P07AtanH0 : Rat := ((1275081394568469517170683776632992799114547998596446716034820977999804475049619985879824975017182293513726792003013298706939 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G022082P07AtanH1 : Rat := ((350884583653262191536435220664184865858199842062100333361917897078693343723091447206125194126552461 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G022082P07AtanH2 : Rat := ((174000544254066557475125963888653268079439494586453897201196595488832733099 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G022082P07AtanH3 : Rat := ((143862705950599947306962515301431737988801430420815 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G022082P07AtanH4 : Rat := ((13217842339112027138305247 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G022082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P07AtanP1 : Rat := ((8926852960988198162521 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G022082P07AtanP2 : Rat := ((79688703787103760985310835432729880729075441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G022082P07AtanP3 : Rat := ((711369341359218649234950738384790152713449146593559198615387746761 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G022082P07AtanP4 : Rat := ((6350289511268765298215175612182703535812707358443793278002932775206326721305158669344481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G022082P07AtanP5 : Rat := ((56688100726801875284429596121609624260308411624565964147385035564411281799718029943355181734478329535772396601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G022082P07AtanP6 : Rat := ((506046339825848548691392159822685725421586733578561081924494183262472778163050487580812523523703458375940751443674594219580665991121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G022082P07AtanH6_exact : hsum (-q11EdgeS001G022082P07AtanDown ^ 2) 6 0 = q11EdgeS001G022082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94482024539 : Int) * (94482024539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07AtanDown ^ 2) = (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) := pow_two q11EdgeS001G022082P07AtanDown
  have hBridge8 : (q11EdgeS001G022082P07AtanDown ^ 2) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P07AtanDown ^ 2)) = N3.frac (-8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082P07AtanH5_exact : hsum (-q11EdgeS001G022082P07AtanDown ^ 2) 5 1 = q11EdgeS001G022082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94482024539 : Int) * (94482024539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07AtanDown ^ 2) = (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) := pow_two q11EdgeS001G022082P07AtanDown
  have hBridge8 : (q11EdgeS001G022082P07AtanDown ^ 2) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P07AtanDown ^ 2)) = N3.frac (-8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8926852960988198162521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH6)) = q11EdgeS001G022082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P07AtanDown ^ 2) 5 0 q11EdgeS001G022082P07AtanH6 q11EdgeS001G022082P07AtanH5 q11EdgeS001G022082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_17b414567e7a2e6e : q11EdgeS001G022082P07AtanH4 = N3.frac (13217842339112027138305247) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanH4_exact : hsum (-q11EdgeS001G022082P07AtanDown ^ 2) 4 2 = q11EdgeS001G022082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94482024539 : Int) * (94482024539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07AtanDown ^ 2) = (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) := pow_two q11EdgeS001G022082P07AtanDown
  have hBridge8 : (q11EdgeS001G022082P07AtanDown ^ 2) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P07AtanDown ^ 2)) = N3.frac (-8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P07AtanH4 = N3.frac (13217842339112027138305247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17b414567e7a2e6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8926852960988198162521 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8926852960988198162521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH5) = N3.frac (-8926852960988198162521) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8926852960988198162521 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13217842339112027138305247 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH5)) = N3.frac (13217842339112027138305247) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13217842339112027138305247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13217842339112027138305247 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH5)) = q11EdgeS001G022082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P07AtanDown ^ 2) 4 1 q11EdgeS001G022082P07AtanH5 q11EdgeS001G022082P07AtanH4 q11EdgeS001G022082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_120de12949e0deeb : q11EdgeS001G022082P07AtanH3 = N3.frac (143862705950599947306962515301431737988801430420815) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanH3_exact : hsum (-q11EdgeS001G022082P07AtanDown ^ 2) 3 3 = q11EdgeS001G022082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94482024539 : Int) * (94482024539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07AtanDown ^ 2) = (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) := pow_two q11EdgeS001G022082P07AtanDown
  have hBridge8 : (q11EdgeS001G022082P07AtanDown ^ 2) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P07AtanDown ^ 2)) = N3.frac (-8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P07AtanH3 = N3.frac (143862705950599947306962515301431737988801430420815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_120de12949e0deeb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P07AtanH4 = N3.frac (13217842339112027138305247) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_17b414567e7a2e6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8926852960988198162521 : Int) * (13217842339112027138305247 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-117993735022777370743183305354325851019413047687 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH4) = N3.frac (-117993735022777370743183305354325851019413047687) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-117993735022777370743183305354325851019413047687 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143862705950599947306962515301431737988801430420815 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH4)) = N3.frac (143862705950599947306962515301431737988801430420815) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143862705950599947306962515301431737988801430420815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143862705950599947306962515301431737988801430420815 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH4)) = q11EdgeS001G022082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P07AtanDown ^ 2) 3 2 q11EdgeS001G022082P07AtanH4 q11EdgeS001G022082P07AtanH3 q11EdgeS001G022082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4fba28df3fa49d75 : q11EdgeS001G022082P07AtanH2 = N3.frac (174000544254066557475125963888653268079439494586453897201196595488832733099) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanH2_exact : hsum (-q11EdgeS001G022082P07AtanDown ^ 2) 2 4 = q11EdgeS001G022082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94482024539 : Int) * (94482024539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07AtanDown ^ 2) = (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) := pow_two q11EdgeS001G022082P07AtanDown
  have hBridge8 : (q11EdgeS001G022082P07AtanDown ^ 2) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P07AtanDown ^ 2)) = N3.frac (-8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P07AtanH2 = N3.frac (174000544254066557475125963888653268079439494586453897201196595488832733099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fba28df3fa49d75
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P07AtanH3 = N3.frac (143862705950599947306962515301431737988801430420815) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_120de12949e0deeb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8926852960988198162521 : Int) * (143862705950599947306962515301431737988801430420815 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-183463031798698230724097736979132997496282240846475930568483687827324945 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH3) = N3.frac (-183463031798698230724097736979132997496282240846475930568483687827324945) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-183463031798698230724097736979132997496282240846475930568483687827324945 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174000544254066557475125963888653268079439494586453897201196595488832733099 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH3)) = N3.frac (174000544254066557475125963888653268079439494586453897201196595488832733099) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174000544254066557475125963888653268079439494586453897201196595488832733099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174000544254066557475125963888653268079439494586453897201196595488832733099 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH3)) = q11EdgeS001G022082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P07AtanDown ^ 2) 2 3 q11EdgeS001G022082P07AtanH3 q11EdgeS001G022082P07AtanH2 q11EdgeS001G022082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dbe138fe1d43cb6c : q11EdgeS001G022082P07AtanH1 = N3.frac (350884583653262191536435220664184865858199842062100333361917897078693343723091447206125194126552461) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanH1_exact : hsum (-q11EdgeS001G022082P07AtanDown ^ 2) 1 5 = q11EdgeS001G022082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94482024539 : Int) * (94482024539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07AtanDown ^ 2) = (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) := pow_two q11EdgeS001G022082P07AtanDown
  have hBridge8 : (q11EdgeS001G022082P07AtanDown ^ 2) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P07AtanDown ^ 2)) = N3.frac (-8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P07AtanH1 = N3.frac (350884583653262191536435220664184865858199842062100333361917897078693343723091447206125194126552461) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dbe138fe1d43cb6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P07AtanH2 = N3.frac (174000544254066557475125963888653268079439494586453897201196595488832733099) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4fba28df3fa49d75
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8926852960988198162521 : Int) * (174000544254066557475125963888653268079439494586453897201196595488832733099 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1553277273687972058743360853791233051246404126747373679343968211972911030714243547663550217982579 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH2) = N3.frac (-1553277273687972058743360853791233051246404126747373679343968211972911030714243547663550217982579) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1553277273687972058743360853791233051246404126747373679343968211972911030714243547663550217982579 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350884583653262191536435220664184865858199842062100333361917897078693343723091447206125194126552461 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH2)) = N3.frac (350884583653262191536435220664184865858199842062100333361917897078693343723091447206125194126552461) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350884583653262191536435220664184865858199842062100333361917897078693343723091447206125194126552461 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350884583653262191536435220664184865858199842062100333361917897078693343723091447206125194126552461 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH2)) = q11EdgeS001G022082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P07AtanDown ^ 2) 1 4 q11EdgeS001G022082P07AtanH2 q11EdgeS001G022082P07AtanH1 q11EdgeS001G022082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_557b21dbf25a4451 : q11EdgeS001G022082P07AtanH0 = N3.frac (1275081394568469517170683776632992799114547998596446716034820977999804475049619985879824975017182293513726792003013298706939) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanH0_exact : hsum (-q11EdgeS001G022082P07AtanDown ^ 2) 0 6 = q11EdgeS001G022082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94482024539 : Int) * (94482024539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P07AtanDown ^ 2) = (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) := pow_two q11EdgeS001G022082P07AtanDown
  have hBridge8 : (q11EdgeS001G022082P07AtanDown ^ 2) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P07AtanDown ^ 2)) = N3.frac (-8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P07AtanH0 = N3.frac (1275081394568469517170683776632992799114547998596446716034820977999804475049619985879824975017182293513726792003013298706939) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_557b21dbf25a4451
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P07AtanH1 = N3.frac (350884583653262191536435220664184865858199842062100333361917897078693343723091447206125194126552461) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_dbe138fe1d43cb6c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-8926852960988198162521 : Int) * (350884583653262191536435220664184865858199842062100333361917897078693343723091447206125194126552461 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3132295084550234708996213508498078678656368854018922816355403487816097848716405461849474856485933047045278123496710514181 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH1) = N3.frac (-3132295084550234708996213508498078678656368854018922816355403487816097848716405461849474856485933047045278123496710514181) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3132295084550234708996213508498078678656368854018922816355403487816097848716405461849474856485933047045278123496710514181 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1275081394568469517170683776632992799114547998596446716034820977999804475049619985879824975017182293513726792003013298706939 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH1)) = N3.frac (1275081394568469517170683776632992799114547998596446716034820977999804475049619985879824975017182293513726792003013298706939) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1275081394568469517170683776632992799114547998596446716034820977999804475049619985879824975017182293513726792003013298706939 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1275081394568469517170683776632992799114547998596446716034820977999804475049619985879824975017182293513726792003013298706939 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P07AtanDown ^ 2)) * q11EdgeS001G022082P07AtanH1)) = q11EdgeS001G022082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P07AtanDown ^ 2) 0 5 q11EdgeS001G022082P07AtanH1 q11EdgeS001G022082P07AtanH0 q11EdgeS001G022082P07AtanH1_exact hBridge33
theorem q11EdgeS001G022082P07AtanP0_exact : (q11EdgeS001G022082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G022082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_13749340cad7a608 : q11EdgeS001G022082P07AtanP1 = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanP1_exact : (q11EdgeS001G022082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G022082P07AtanP1 = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13749340cad7a608
  have hBridge2 : q11EdgeS001G022082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94482024539 : Int) * (94482024539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P07AtanDown ^ 2) = (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) := pow_two q11EdgeS001G022082P07AtanDown
  have hBridge10 : (q11EdgeS001G022082P07AtanDown ^ 2) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8926852960988198162521 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P07AtanP0 * (q11EdgeS001G022082P07AtanDown ^ 2)) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8926852960988198162521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8926852960988198162521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P07AtanP0 * (q11EdgeS001G022082P07AtanDown ^ 2)) = q11EdgeS001G022082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P07AtanDown ^ 2) 0 q11EdgeS001G022082P07AtanP0 q11EdgeS001G022082P07AtanP1 q11EdgeS001G022082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f404f1f95a6d4d43 : q11EdgeS001G022082P07AtanP2 = N3.frac (79688703787103760985310835432729880729075441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanP2_exact : (q11EdgeS001G022082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G022082P07AtanP2 = N3.frac (79688703787103760985310835432729880729075441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f404f1f95a6d4d43
  have hBridge2 : q11EdgeS001G022082P07AtanP1 = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_13749340cad7a608
  have hBridge3 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94482024539 : Int) * (94482024539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P07AtanDown ^ 2) = (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) := pow_two q11EdgeS001G022082P07AtanDown
  have hBridge10 : (q11EdgeS001G022082P07AtanDown ^ 2) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8926852960988198162521 : Int) * (8926852960988198162521 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (79688703787103760985310835432729880729075441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P07AtanP1 * (q11EdgeS001G022082P07AtanDown ^ 2)) = N3.frac (79688703787103760985310835432729880729075441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79688703787103760985310835432729880729075441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (79688703787103760985310835432729880729075441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P07AtanP1 * (q11EdgeS001G022082P07AtanDown ^ 2)) = q11EdgeS001G022082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P07AtanDown ^ 2) 1 q11EdgeS001G022082P07AtanP1 q11EdgeS001G022082P07AtanP2 q11EdgeS001G022082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_355d1aa251d28afc : q11EdgeS001G022082P07AtanP3 = N3.frac (711369341359218649234950738384790152713449146593559198615387746761) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanP3_exact : (q11EdgeS001G022082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G022082P07AtanP3 = N3.frac (711369341359218649234950738384790152713449146593559198615387746761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_355d1aa251d28afc
  have hBridge2 : q11EdgeS001G022082P07AtanP2 = N3.frac (79688703787103760985310835432729880729075441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f404f1f95a6d4d43
  have hBridge3 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94482024539 : Int) * (94482024539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P07AtanDown ^ 2) = (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) := pow_two q11EdgeS001G022082P07AtanDown
  have hBridge10 : (q11EdgeS001G022082P07AtanDown ^ 2) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79688703787103760985310835432729880729075441 : Int) * (8926852960988198162521 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (711369341359218649234950738384790152713449146593559198615387746761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P07AtanP2 * (q11EdgeS001G022082P07AtanDown ^ 2)) = N3.frac (711369341359218649234950738384790152713449146593559198615387746761) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (711369341359218649234950738384790152713449146593559198615387746761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (711369341359218649234950738384790152713449146593559198615387746761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P07AtanP2 * (q11EdgeS001G022082P07AtanDown ^ 2)) = q11EdgeS001G022082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P07AtanDown ^ 2) 2 q11EdgeS001G022082P07AtanP2 q11EdgeS001G022082P07AtanP3 q11EdgeS001G022082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bbf45b221121919f : q11EdgeS001G022082P07AtanP4 = N3.frac (6350289511268765298215175612182703535812707358443793278002932775206326721305158669344481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanP4_exact : (q11EdgeS001G022082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G022082P07AtanP4 = N3.frac (6350289511268765298215175612182703535812707358443793278002932775206326721305158669344481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bbf45b221121919f
  have hBridge2 : q11EdgeS001G022082P07AtanP3 = N3.frac (711369341359218649234950738384790152713449146593559198615387746761) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_355d1aa251d28afc
  have hBridge3 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94482024539 : Int) * (94482024539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P07AtanDown ^ 2) = (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) := pow_two q11EdgeS001G022082P07AtanDown
  have hBridge10 : (q11EdgeS001G022082P07AtanDown ^ 2) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (711369341359218649234950738384790152713449146593559198615387746761 : Int) * (8926852960988198162521 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6350289511268765298215175612182703535812707358443793278002932775206326721305158669344481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P07AtanP3 * (q11EdgeS001G022082P07AtanDown ^ 2)) = N3.frac (6350289511268765298215175612182703535812707358443793278002932775206326721305158669344481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6350289511268765298215175612182703535812707358443793278002932775206326721305158669344481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6350289511268765298215175612182703535812707358443793278002932775206326721305158669344481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P07AtanP3 * (q11EdgeS001G022082P07AtanDown ^ 2)) = q11EdgeS001G022082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P07AtanDown ^ 2) 3 q11EdgeS001G022082P07AtanP3 q11EdgeS001G022082P07AtanP4 q11EdgeS001G022082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d6485e0f3a5979fd : q11EdgeS001G022082P07AtanP5 = N3.frac (56688100726801875284429596121609624260308411624565964147385035564411281799718029943355181734478329535772396601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanP5_exact : (q11EdgeS001G022082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G022082P07AtanP5 = N3.frac (56688100726801875284429596121609624260308411624565964147385035564411281799718029943355181734478329535772396601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6485e0f3a5979fd
  have hBridge2 : q11EdgeS001G022082P07AtanP4 = N3.frac (6350289511268765298215175612182703535812707358443793278002932775206326721305158669344481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bbf45b221121919f
  have hBridge3 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94482024539 : Int) * (94482024539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P07AtanDown ^ 2) = (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) := pow_two q11EdgeS001G022082P07AtanDown
  have hBridge10 : (q11EdgeS001G022082P07AtanDown ^ 2) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6350289511268765298215175612182703535812707358443793278002932775206326721305158669344481 : Int) * (8926852960988198162521 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (56688100726801875284429596121609624260308411624565964147385035564411281799718029943355181734478329535772396601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P07AtanP4 * (q11EdgeS001G022082P07AtanDown ^ 2)) = N3.frac (56688100726801875284429596121609624260308411624565964147385035564411281799718029943355181734478329535772396601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (56688100726801875284429596121609624260308411624565964147385035564411281799718029943355181734478329535772396601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (56688100726801875284429596121609624260308411624565964147385035564411281799718029943355181734478329535772396601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P07AtanP4 * (q11EdgeS001G022082P07AtanDown ^ 2)) = q11EdgeS001G022082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P07AtanDown ^ 2) 4 q11EdgeS001G022082P07AtanP4 q11EdgeS001G022082P07AtanP5 q11EdgeS001G022082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7459dafe4f57e5f8 : q11EdgeS001G022082P07AtanP6 = N3.frac (506046339825848548691392159822685725421586733578561081924494183262472778163050487580812523523703458375940751443674594219580665991121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanP6_exact : (q11EdgeS001G022082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G022082P07AtanP6 = N3.frac (506046339825848548691392159822685725421586733578561081924494183262472778163050487580812523523703458375940751443674594219580665991121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7459dafe4f57e5f8
  have hBridge2 : q11EdgeS001G022082P07AtanP5 = N3.frac (56688100726801875284429596121609624260308411624565964147385035564411281799718029943355181734478329535772396601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6485e0f3a5979fd
  have hBridge3 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94482024539 : Int) * (94482024539 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8926852960988198162521 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P07AtanDown ^ 2) = (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanDown) := pow_two q11EdgeS001G022082P07AtanDown
  have hBridge10 : (q11EdgeS001G022082P07AtanDown ^ 2) = N3.frac (8926852960988198162521) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (56688100726801875284429596121609624260308411624565964147385035564411281799718029943355181734478329535772396601 : Int) * (8926852960988198162521 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (506046339825848548691392159822685725421586733578561081924494183262472778163050487580812523523703458375940751443674594219580665991121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P07AtanP5 * (q11EdgeS001G022082P07AtanDown ^ 2)) = N3.frac (506046339825848548691392159822685725421586733578561081924494183262472778163050487580812523523703458375940751443674594219580665991121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (506046339825848548691392159822685725421586733578561081924494183262472778163050487580812523523703458375940751443674594219580665991121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (506046339825848548691392159822685725421586733578561081924494183262472778163050487580812523523703458375940751443674594219580665991121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P07AtanP5 * (q11EdgeS001G022082P07AtanDown ^ 2)) = q11EdgeS001G022082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P07AtanDown ^ 2) 5 q11EdgeS001G022082P07AtanP5 q11EdgeS001G022082P07AtanP6 q11EdgeS001G022082P07AtanP5_exact hBridge19
def q11EdgeS001G022082P07AtanSeries : QI := ⟨((1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443 : Rat) / (6435 * 2 ^ 520)), ((1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G022082P07AtanShifted : QI := ⟨((1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443 : Rat) / (6435 * 2 ^ 520)), ((1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G022082P07AtanPositive : QI := ⟨((625640794781182819504232055580213991594547333400448477610566682643434155181789738540731644450072788690311533499809035738809180194511526397908340342572695141316270642772531151 : Rat) / (122737884521484375 * 2 ^ 520)), ((625640794781566879146863417853474109698287433671545400067899572073396819485628529130596295106954112708654361160709305188160242325952703145465532163182717797312684535139575857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G022082P07AtanValue : QI := ⟨((1632858332237 : Rat) / 1099511627776), ((1632858332239 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ebf088cc91a27671 : q11EdgeS001G022082P07AtanSeries.lo = N3.frac (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3fdd751306385620 : q11EdgeS001G022082P07AtanSeries.hi = N3.frac (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanSeries_exact : atser q11EdgeS001G022082P07AtanRatio = q11EdgeS001G022082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082P07AtanRatio q11EdgeS001G022082P07AtanDown q11EdgeS001G022082P07AtanUp q11EdgeS001G022082P07AtanH0 q11EdgeS001G022082P07AtanP6 q11EdgeS001G022082P07AtanSeries
    q11EdgeS001G022082P07AtanDown_exact q11EdgeS001G022082P07AtanUp_exact q11EdgeS001G022082P07AtanH0_exact q11EdgeS001G022082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P07AtanDown = N3.frac (94482024539) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G022082P07AtanUp = N3.frac (23620506135) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G022082P07AtanH0 = N3.frac (1275081394568469517170683776632992799114547998596446716034820977999804475049619985879824975017182293513726792003013298706939) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_557b21dbf25a4451
  have hBridge7 : q11EdgeS001G022082P07AtanP6 = N3.frac (506046339825848548691392159822685725421586733578561081924494183262472778163050487580812523523703458375940751443674594219580665991121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7459dafe4f57e5f8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (94482024539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94482024539 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (94482024539 : Int) * (1275081394568469517170683776632992799114547998596446716034820977999804475049619985879824975017182293513726792003013298706939 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (120472271610840478236994026435247620442951021475282816182607920421849505548840208748522456794598479402400235295370451450372347567576121 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanH0) = N3.frac (120472271610840478236994026435247620442951021475282816182607920421849505548840208748522456794598479402400235295370451450372347567576121) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (94482024539 : Int) * (506046339825848548691392159822685725421586733578561081924494183262472778163050487580812523523703458375940751443674594219580665991121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (47812282697296955563957650382439202598167373882286463426700448768167716104220839510706243593125064902434799165111362687385288038463057078118219 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanP6) = N3.frac (47812282697296955563957650382439202598167373882286463426700448768167716104220839510706243593125064902434799165111362687385288038463057078118219) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (47812282697296955563957650382439202598167373882286463426700448768167716104220839510706243593125064902434799165111362687385288038463057078118219 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (47812282697296955563957650382439202598167373882286463426700448768167716104220839510706243593125064902434799165111362687385288038463057078118219 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanP6) / (13 : Rat)) = N3.frac (47812282697296955563957650382439202598167373882286463426700448768167716104220839510706243593125064902434799165111362687385288038463057078118219) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((120472271610840478236994026435247620442951021475282816182607920421849505548840208748522456794598479402400235295370451450372347567576121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (47812282697296955563957650382439202598167373882286463426700448768167716104220839510706243593125064902434799165111362687385288038463057078118219 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanH0) - ((q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanP6) / (13 : Rat))) = N3.frac (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((120472271610840478236994026435247620442951021475282816182607920421849505548840208748522456794598479402400235295370451450372347567576121 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (47812282697296955563957650382439202598167373882286463426700448768167716104220839510706243593125064902434799165111362687385288038463057078118219 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1893346516073653782060000068576547602704416230439194374236985621058235268436046774693128696569631148643743443750119692647212872985239079456703049740304623221253 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanH0) + ((q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanP6) / (13 : Rat))) = N3.frac (1893346516073653782060000068576547602704416230439194374236985621058235268436046774693128696569631148643743443750119692647212872985239079456703049740304623221253) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23620506135 : Int) * 1099511627776 - (94482024539 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G022082P07AtanUp - q11EdgeS001G022082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1893346516073653782060000068576547602704416230439194374236985621058235268436046774693128696569631148643743443750119692647212872985239079456703049740304623221253 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanH0) + ((q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P07AtanUp - q11EdgeS001G022082P07AtanDown)) = N3.frac (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082P07AtanSeries.lo = N3.frac (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebf088cc91a27671
  have hBridge52 : q11EdgeS001G022082P07AtanSeries.hi = N3.frac (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fdd751306385620
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanH0) - ((q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanP6) / (13 : Rat))) = q11EdgeS001G022082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanH0) + ((q11EdgeS001G022082P07AtanDown * q11EdgeS001G022082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P07AtanUp - q11EdgeS001G022082P07AtanDown)) = q11EdgeS001G022082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a21b156895662bcc : q11EdgeS001G022082P07AtanShifted.lo = N3.frac (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_360c4ebca418784d : q11EdgeS001G022082P07AtanShifted.hi = N3.frac (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanShifted_exact : atanS q11EdgeS001G022082P07AtanReduced = q11EdgeS001G022082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082P07AtanReduced q11EdgeS001G022082P07AtanRatio q11EdgeS001G022082P07AtanIndex q11EdgeS001G022082P07AtanSeries q11EdgeS001G022082P07AtanShifted
    q11EdgeS001G022082P07AtanIndex_exact q11EdgeS001G022082P07AtanRatio_exact q11EdgeS001G022082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P07AtanSeries.lo = N3.frac (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ebf088cc91a27671
  have hBridge5 : q11EdgeS001G022082P07AtanSeries.hi = N3.frac (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fdd751306385620
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082P07AtanSeries.lo) = N3.frac (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082P07AtanSeries.hi) = N3.frac (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082P07AtanShifted.lo = N3.frac (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a21b156895662bcc
  have hBridge17 : q11EdgeS001G022082P07AtanShifted.hi = N3.frac (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_360c4ebca418784d
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082P07AtanSeries.lo) = q11EdgeS001G022082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082P07AtanSeries.hi) = q11EdgeS001G022082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d5b50554e7ea48a2 : q11EdgeS001G022082P07AtanPositive.lo = N3.frac (625640794781182819504232055580213991594547333400448477610566682643434155181789738540731644450072788690311533499809035738809180194511526397908340342572695141316270642772531151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d85b347ebbfde17 : q11EdgeS001G022082P07AtanPositive.hi = N3.frac (625640794781566879146863417853474109698287433671545400067899572073396819485628529130596295106954112708654361160709305188160242325952703145465532163182717797312684535139575857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G022082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P07AtanPositive_exact : atanP q11EdgeS001G022082P07AtanMagnitude = q11EdgeS001G022082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082P07AtanMagnitude q11EdgeS001G022082P07AtanReduced q11EdgeS001G022082P07AtanShifted q11EdgeS001G022082P07AtanPositive
    q11EdgeS001G022082P07AtanReduced_exact q11EdgeS001G022082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P07AtanMagnitude = N3.frac (49940045461555310507) (4291393089062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4291393089062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4291393089062499999 rfl
  have hInt7 : (1 : Int) * 4291393089062500000 < (49940045461555310507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45648652372492810506 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082P07AtanShifted.lo = N3.frac (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a21b156895662bcc
  have hBridge24 : q11EdgeS001G022082P07AtanShifted.hi = N3.frac (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_360c4ebca418784d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1893346516093742233981283478585488180878135255616686603285034710414013943471236041832433888335105318416957014584533178948979124603571287180199269856250600503813 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (625640794781182819504232055580213991594547333400448477610566682643434155181789738540731644450072788690311533499809035738809180194511526397908340342572695141316270642772531151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P07AtanShifted.hi) = N3.frac (625640794781182819504232055580213991594547333400448477610566682643434155181789738540731644450072788690311533499809035738809180194511526397908340342572695141316270642772531151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1893346516073606447900129744590539284630537615628622188536842157459442834991766288654185517938515549462586249935866282196039412736178568021544971313797286184443 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (625640794781566879146863417853474109698287433671545400067899572073396819485628529130596295106954112708654361160709305188160242325952703145465532163182717797312684535139575857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P07AtanShifted.lo) = N3.frac (625640794781566879146863417853474109698287433671545400067899572073396819485628529130596295106954112708654361160709305188160242325952703145465532163182717797312684535139575857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082P07AtanPositive.lo = N3.frac (625640794781182819504232055580213991594547333400448477610566682643434155181789738540731644450072788690311533499809035738809180194511526397908340342572695141316270642772531151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5b50554e7ea48a2
  have hBridge46 : q11EdgeS001G022082P07AtanPositive.hi = N3.frac (625640794781566879146863417853474109698287433671545400067899572073396819485628529130596295106954112708654361160709305188160242325952703145465532163182717797312684535139575857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d85b347ebbfde17
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (625640794781182819504232055580213991594547333400448477610566682643434155181789738540731644450072788690311533499809035738809180194511526397908340342572695141316270642772531151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (625640794781182819504232055580213991594547333400448477610566682643434155181789738540731644450072788690311533499809035738809180194511526397908340342572695141316270642772531151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P07AtanShifted.hi) = q11EdgeS001G022082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (625640794781566879146863417853474109698287433671545400067899572073396819485628529130596295106954112708654361160709305188160242325952703145465532163182717797312684535139575857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (625640794781566879146863417853474109698287433671545400067899572073396819485628529130596295106954112708654361160709305188160242325952703145465532163182717797312684535139575857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P07AtanShifted.lo) = q11EdgeS001G022082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082P07AtanValue_exact : atanI q11EdgeS001G022082P07AtanArgument = q11EdgeS001G022082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082P07AtanArgument q11EdgeS001G022082P07AtanMagnitude q11EdgeS001G022082P07AtanPositive q11EdgeS001G022082P07AtanValue
    q11EdgeS001G022082P07AtanMagnitude_exact q11EdgeS001G022082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P07AtanArgument = N3.frac (49940045461555310507) (4291393089062500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4291393089062500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4291393089062499999 rfl
  have hInt7 : (0 : Int) * 4291393089062500000 ≤ (49940045461555310507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49940045461555310507 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P07AtanPositive.lo = N3.frac (625640794781182819504232055580213991594547333400448477610566682643434155181789738540731644450072788690311533499809035738809180194511526397908340342572695141316270642772531151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d5b50554e7ea48a2
  have hBridge10 : q11EdgeS001G022082P07AtanPositive.hi = N3.frac (625640794781566879146863417853474109698287433671545400067899572073396819485628529130596295106954112708654361160709305188160242325952703145465532163182717797312684535139575857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d85b347ebbfde17
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1632858332237 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (625640794781182819504232055580213991594547333400448477610566682643434155181789738540731644450072788690311533499809035738809180194511526397908340342572695141316270642772531151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 287111337129979090159326616193947663553338203764633046138939904452187219593899480758740529776911424776337055223335622210328941846227770936695993418592871268587535535676850176 rfl
  have hInt13 : (625640794781182819504232055580213991594547333400448477610566682643434155181789738540731644450072788690311533499809035738809180194511526397908340342572695141316270642772531151 : Int) * 1099511627776 < ((1632858332237 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 134174034106254368511370897787764347336943627561109392267559694621785200003382134454736331105432440248982061023881358928557319071227679149267388082159819931412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G022082P07AtanPositive.lo) = N3.frac (1632858332237) 1099511627776 := root129_rdn_cert (1632858332237 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1632858332239 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (625640794781566879146863417853474109698287433671545400067899572073396819485628529130596295106954112708654361160709305188160242325952703145465532163182717797312684535139575857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 288104008726423608469217276717519735382292468565025772372114080997853286949891116814435895956775283202111750829108152086842995428301731185131607712696106083696921888300204031 rfl
  have hInt17 : (625640794781566879146863417853474109698287433671545400067899572073396819485628529130596295106954112708654361160709305188160242325952703145465532163182717797312684535139575857 : Int) * 1099511627776 ≤ (1632858332239 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133181362509809850201480237264192275507989362760716666034385518076119132647390498399040964925568581823207365418108829052043265489153718900831773788056585116303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G022082P07AtanPositive.hi) = N3.frac (1632858332239) 1099511627776 := root129_rup_cert (1632858332239 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082P07AtanValue.lo = N3.frac (1632858332237) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G022082P07AtanValue.hi = N3.frac (1632858332239) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1632858332237 : Int) * 1099511627776 = (1632858332237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082P07AtanPositive.lo) = q11EdgeS001G022082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1632858332239 : Int) * 1099511627776 = (1632858332239 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082P07AtanPositive.hi) = q11EdgeS001G022082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082P07 : EV := ⟨⟨((-438511350303 : Rat) / 549755813888), ((-877022700603 : Rat) / 1099511627776)⟩, ⟨((271623282155 : Rat) / 1099511627776), ((543246564313 : Rat) / 2199023255552)⟩, ⟨((1632858332237 : Rat) / 1099511627776), ((1632858332239 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G022082P07AtU_exact : edge q11EdgeS001G022082P07U q11EdgeS001G022082Y = q11EdgeS001G022082P07 := by
  refine q11Edge082_exact q11EdgeS001G022082P07U q11EdgeS001G022082Y q11EdgeS001G022082P07LogArgument q11EdgeS001G022082P07AtanArgument q11EdgeS001G022082P07LogValue q11EdgeS001G022082P07AtanValue q11EdgeS001G022082P07
    q11EdgeS001G022082P07LogArgument_exact q11EdgeS001G022082P07AtanArgument_exact q11EdgeS001G022082P07LogValue_exact q11EdgeS001G022082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P07U = N3.frac (49940045461555310507) (39152401222117855625) := rfl
  have hBridge5 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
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
  have hInt17 : 0 < (39152401222117855625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39152401222117855624 rfl
  have hInt18 : (0 : Int) * 39152401222117855625 ≤ (49940045461555310507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49940045461555310507 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082P07LogValue.lo = N3.frac (271623282155) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G022082P07LogValue.hi = N3.frac (543246564313) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (271623282155 : Int) * (1099511627776 : Int) = (271623282155 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.lo) = N3.frac (271623282155) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (543246564313 : Int) * (2199023255552 : Int) = (543246564313 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.hi) = N3.frac (543246564313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082P07AtanValue.lo = N3.frac (1632858332237) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G022082P07AtanValue.hi = N3.frac (1632858332239) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((271623282155 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827888345621 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.lo) - (1 : Rat)) = N3.frac (-827888345621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39152401222117855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43048520399069855172358307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49940045461555310507 : Int) * (-827888345621 : Int) * (43048520399069855172358307840000 : Int) = (-41344781617404555373227188739847 : Int) * 39152401222117855625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.lo) - (1 : Rat))) = N3.frac (-41344781617404555373227188739847) (43048520399069855172358307840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (1632858332237 : Int) * (2152426019953492758617915392 : Int) = (350361848118999067792890625 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082P07AtanValue.lo) = N3.frac (350361848118999067792890625) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43048520399069855172358307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43048520399069855172358307840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-41344781617404555373227188739847 : Int) * 2152426019953492758617915392 + (350361848118999067792890625 : Int) * 43048520399069855172358307840000) * (43048520399069855172358307840000 : Int) = (-34337544655024574017369376239847 : Int) * 43048520399069855172358307840000 * 2152426019953492758617915392 := rfl
  have hBridge57 : ((q11EdgeS001G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P07AtanValue.lo)) = N3.frac (-34337544655024574017369376239847) (43048520399069855172358307840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((543246564313 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655776691239 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1655776691239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39152401222117855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86097040798139710344716615680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49940045461555310507 : Int) * (-1655776691239 : Int) * (86097040798139710344716615680000 : Int) = (-82689563234659290610069711548173 : Int) * 39152401222117855625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.hi) - (1 : Rat))) = N3.frac (-82689563234659290610069711548173) (86097040798139710344716615680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (1632858332239 : Int) * (2152426019953492758617915392 : Int) = (350361848119428207101796875 : Int) * 62643841955388569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082P07AtanValue.hi) = N3.frac (350361848119428207101796875) (2152426019953492758617915392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86097040798139710344716615680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152426019953492758617915392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86097040798139710344716615680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82689563234659290610069711548173 : Int) * 2152426019953492758617915392 + (350361848119428207101796875 : Int) * 86097040798139710344716615680000) * (86097040798139710344716615680000 : Int) = (-68675089309882162325997836548173 : Int) * 86097040798139710344716615680000 * 2152426019953492758617915392 := rfl
  have hBridge77 : ((q11EdgeS001G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P07AtanValue.hi)) = N3.frac (-68675089309882162325997836548173) (86097040798139710344716615680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43048520399069855172358307840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-877022700606 : Int) * 43048520399069855172358307840000 ≤ (-34337544655024574017369376239847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7567478588182176789149387849728 rfl
  have hInt80 : (-34337544655024574017369376239847 : Int) * 1099511627776 < ((-877022700606 : Int)+1) * 43048520399069855172358307840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35481041810887678383208919990271 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P07AtanValue.lo))) = N3.frac (-877022700606) 1099511627776 := root129_rdn_cert (-877022700606 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86097040798139710344716615680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-877022700603 : Int)-1) * 86097040798139710344716615680000 < (-68675089309882162325997836548173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26543604013138440208691601866751 rfl
  have hInt84 : (-68675089309882162325997836548173 : Int) * 1099511627776 ≤ (-877022700603 : Int) * 86097040798139710344716615680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59553436785001270136025013813248 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P07AtanValue.hi))) = N3.frac (-877022700603) 1099511627776 := root129_rup_cert (-877022700603 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082P07.g.lo = N3.frac (-438511350303) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-877022700606 : Int) * 549755813888 = (-438511350303 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P07AtanValue.lo))) = q11EdgeS001G022082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082P07.g.hi = N3.frac (-877022700603) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-877022700603 : Int) * 1099511627776 = (-877022700603 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P07AtanValue.hi))) = q11EdgeS001G022082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082P07.l.lo = N3.frac (271623282155) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (271623282155 : Int) * 1099511627776 = (271623282155 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.lo) = q11EdgeS001G022082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082P07.l.hi = N3.frac (543246564313) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (543246564313 : Int) * 2199023255552 = (543246564313 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P07LogValue.hi) = q11EdgeS001G022082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082P07.a.lo = N3.frac (1632858332237) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1632858332237 : Int) * 1099511627776 = (1632858332237 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G022082P07AtanValue.lo = q11EdgeS001G022082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082P07.a.hi = N3.frac (1632858332239) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1632858332239 : Int) * 1099511627776 = (1632858332239 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G022082P07AtanValue.hi = q11EdgeS001G022082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082P07_exact : edge (q11EdgeS001G022082X - pinnedEdge 7) q11EdgeS001G022082Y = q11EdgeS001G022082P07 := by
  rw [q11EdgeS001G022082P07U_exact]
  exact q11EdgeS001G022082P07AtU_exact

end Li2Lean.P0.Q11Data
end
