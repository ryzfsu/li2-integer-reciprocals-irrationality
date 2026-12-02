/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G003.Coordinates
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
def q11EdgeS001G003082P06U : Rat := ((439099590716780778561 : Rat) / 312848121442548445000)
def q11EdgeS001G003082P06LogArgument : Rat := ((193378945460415736368462714494513317230721 : Rat) / 97873947090131540135292816171918025000000)
def q11EdgeS001G003082P06AtanArgument : Rat := ((439099590716780778561 : Rat) / 23885034912500000000)
theorem q11EdgeS001G003082P06U_exact : q11EdgeS001G003082X - pinnedEdge 6 = q11EdgeS001G003082P06U := by
  have hBridge1 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751947712159329223561 : Int) * 32 - (32 : Int) * 312848121442548445000) * (312848121442548445000 : Int) = (439099590716780778561 : Int) * 312848121442548445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G003082X - pinnedEdge 6) = N3.frac (439099590716780778561) (312848121442548445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082P06U = N3.frac (439099590716780778561) (312848121442548445000) := rfl
  have hInt9 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (439099590716780778561 : Int) * 312848121442548445000 = (439099590716780778561 : Int) * 312848121442548445000 := rfl
  have hBridge12 : (q11EdgeS001G003082X - pinnedEdge 6) = q11EdgeS001G003082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G003082P06LogArgument_exact : q11EdgeS001G003082P06U ^ 2 + q11EdgeS001G003082Y ^ 2 = q11EdgeS001G003082P06LogArgument := by
  have hBridge1 : q11EdgeS001G003082P06U = N3.frac (439099590716780778561) (312848121442548445000) := rfl
  have hInt2 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (439099590716780778561 : Int) * (439099590716780778561 : Int) * (97873947090131540135292816171918025000000 : Int) = (192808450567644392485806464494513317230721 : Int) * 312848121442548445000 * 312848121442548445000 := rfl
  have hBridge6 : (q11EdgeS001G003082P06U * q11EdgeS001G003082P06U) = N3.frac (192808450567644392485806464494513317230721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06U ^ 2) = (q11EdgeS001G003082P06U * q11EdgeS001G003082P06U) := pow_two q11EdgeS001G003082P06U
  have hBridge8 : (q11EdgeS001G003082P06U ^ 2) = N3.frac (192808450567644392485806464494513317230721) (97873947090131540135292816171918025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt10 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4777006982500000 : Int) * (4777006982500000 : Int) * (3914957883605261605411712646876721 : Int) = (22819795710853755306250000000000 : Int) * 62569624288509689 * 62569624288509689 := rfl
  have hBridge14 : (q11EdgeS001G003082Y * q11EdgeS001G003082Y) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G003082Y ^ 2) = (q11EdgeS001G003082Y * q11EdgeS001G003082Y) := pow_two q11EdgeS001G003082Y
  have hBridge16 : (q11EdgeS001G003082Y ^ 2) = N3.frac (22819795710853755306250000000000) (3914957883605261605411712646876721) := hBridge15.trans hBridge14
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3914957883605261605411712646876721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((192808450567644392485806464494513317230721 : Int) * 3914957883605261605411712646876721 + (22819795710853755306250000000000 : Int) * 97873947090131540135292816171918025000000) * (97873947090131540135292816171918025000000 : Int) = (193378945460415736368462714494513317230721 : Int) * 97873947090131540135292816171918025000000 * 3914957883605261605411712646876721 := rfl
  have hBridge21 : ((q11EdgeS001G003082P06U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = N3.frac (193378945460415736368462714494513317230721) (97873947090131540135292816171918025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G003082P06LogArgument = N3.frac (193378945460415736368462714494513317230721) (97873947090131540135292816171918025000000) := rfl
  have hInt23 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193378945460415736368462714494513317230721 : Int) * 97873947090131540135292816171918025000000 = (193378945460415736368462714494513317230721 : Int) * 97873947090131540135292816171918025000000 := rfl
  have hBridge26 : ((q11EdgeS001G003082P06U ^ 2) + (q11EdgeS001G003082Y ^ 2)) = q11EdgeS001G003082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G003082P06AtanArgument_exact : q11EdgeS001G003082P06U / q11EdgeS001G003082Y = q11EdgeS001G003082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G003082P06U = N3.frac (439099590716780778561) (312848121442548445000) := rfl
  have hBridge2 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
  have hInt3 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4777006982500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (439099590716780778561 : Int) * 62569624288509689 * (23885034912500000000 : Int) = (439099590716780778561 : Int) * 312848121442548445000 * (4777006982500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G003082P06U / q11EdgeS001G003082Y) = N3.frac (439099590716780778561) (23885034912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G003082P06AtanArgument = N3.frac (439099590716780778561) (23885034912500000000) := rfl
  have hInt10 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (439099590716780778561 : Int) * 23885034912500000000 = (439099590716780778561 : Int) * 23885034912500000000 := rfl
  have hBridge13 : (q11EdgeS001G003082P06U / q11EdgeS001G003082Y) = q11EdgeS001G003082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G003082P06LogK : Int := 1
def q11EdgeS001G003082P06LogDown : Rat := ((271551323695 : Rat) / 274877906944)
def q11EdgeS001G003082P06LogUp : Rat := ((1086205294781 : Rat) / 1099511627776)
def q11EdgeS001G003082P06LogY : Rat := ((-3326583249 : Rat) / 546429230639)
theorem q11EdgeS001G003082P06LogK_exact : logRed q11EdgeS001G003082P06LogArgument = q11EdgeS001G003082P06LogK := by
  have hBridge1 : q11EdgeS001G003082P06LogArgument = N3.frac (193378945460415736368462714494513317230721) (97873947090131540135292816171918025000000) := rfl
  have hInt2 : (97873947090131540135292816171918025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (42171232581639241295016269091423359599681 : Int) * 193378945460415736368462714494513317230721 + (-83321749330221702011998488358229624051523 : Int) * 97873947090131540135292816171918025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G003082P06LogArgument.num = (193378945460415736368462714494513317230721 : Int) ∧ q11EdgeS001G003082P06LogArgument.den = (97873947090131540135292816171918025000000 : Nat) := N3.canonical hInt2 (42171232581639241295016269091423359599681) (-83321749330221702011998488358229624051523) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 193378945460415736368462714494513317230721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (193378945460415736368462714494513317230721 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 193378945460415736368462714494513317230721 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97873947090131540135292816171918025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97873947090131540135292816171918025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97873947090131540135292816171918025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195747894180263080270585632343836050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193378945460415736368462714494513317230721 : Int) * 1 * (195747894180263080270585632343836050000000 : Int) = (193378945460415736368462714494513317230721 : Int) * 97873947090131540135292816171918025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G003082P06LogArgument / pow2z (1 : Int)) = N3.frac (193378945460415736368462714494513317230721) (195747894180263080270585632343836050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (195747894180263080270585632343836050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195747894180263080270585632343836049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (193378945460415736368462714494513317230721 : Int) * 3 ≤ (4 : Int) * 195747894180263080270585632343836050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202854740339805111976954385891804248307837 rfl
  have hBridge42 : (q11EdgeS001G003082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (195747894180263080270585632343836050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195747894180263080270585632343836049999999 rfl
  have hInt45 : (2 : Int) * 195747894180263080270585632343836050000000 ≤ (193378945460415736368462714494513317230721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188641048020721048564216878795867851692163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G003082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G003082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G003082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 193378945460415736368462714494513317230721 : Int) - (Nat.log2 97873947090131540135292816171918025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G003082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G003082P06LogDown_exact : rdn (q11EdgeS001G003082P06LogArgument / pow2z q11EdgeS001G003082P06LogK) = q11EdgeS001G003082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G003082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P06LogArgument = N3.frac (193378945460415736368462714494513317230721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195747894180263080270585632343836050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193378945460415736368462714494513317230721 : Int) * 1 * (195747894180263080270585632343836050000000 : Int) = (193378945460415736368462714494513317230721 : Int) * 97873947090131540135292816171918025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P06LogArgument / pow2z q11EdgeS001G003082P06LogK) = N3.frac (193378945460415736368462714494513317230721) (195747894180263080270585632343836050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195747894180263080270585632343836050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086205294780 : Int) * 195747894180263080270585632343836050000000 ≤ (193378945460415736368462714494513317230721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 151126504911853181356747443018696264106496 rfl
  have hInt18 : (193378945460415736368462714494513317230721 : Int) * 1099511627776 < ((1086205294780 : Int)+1) * 195747894180263080270585632343836050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44621389268409898913838189325139785893503 rfl
  have hBridge19 : (rdn (q11EdgeS001G003082P06LogArgument / pow2z q11EdgeS001G003082P06LogK)) = N3.frac (1086205294780) 1099511627776 := root129_rdn_cert (1086205294780 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P06LogDown = N3.frac (271551323695) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086205294780 : Int) * 274877906944 = (271551323695 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G003082P06LogArgument / pow2z q11EdgeS001G003082P06LogK)) = q11EdgeS001G003082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P06LogUp_exact : rup (q11EdgeS001G003082P06LogArgument / pow2z q11EdgeS001G003082P06LogK) = q11EdgeS001G003082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G003082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G003082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G003082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P06LogArgument = N3.frac (193378945460415736368462714494513317230721) (97873947090131540135292816171918025000000) := rfl
  have hInt10 : (97873947090131540135292816171918025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195747894180263080270585632343836050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193378945460415736368462714494513317230721 : Int) * 1 * (195747894180263080270585632343836050000000 : Int) = (193378945460415736368462714494513317230721 : Int) * 97873947090131540135292816171918025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P06LogArgument / pow2z q11EdgeS001G003082P06LogK) = N3.frac (193378945460415736368462714494513317230721) (195747894180263080270585632343836050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195747894180263080270585632343836050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086205294781 : Int)-1) * 195747894180263080270585632343836050000000 < (193378945460415736368462714494513317230721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151126504911853181356747443018696264106495 rfl
  have hInt18 : (193378945460415736368462714494513317230721 : Int) * 1099511627776 ≤ (1086205294781 : Int) * 195747894180263080270585632343836050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44621389268409898913838189325139785893504 rfl
  have hBridge19 : (rup (q11EdgeS001G003082P06LogArgument / pow2z q11EdgeS001G003082P06LogK)) = N3.frac (1086205294781) 1099511627776 := root129_rup_cert (1086205294781 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G003082P06LogUp = N3.frac (1086205294781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086205294781 : Int) * 1099511627776 = (1086205294781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G003082P06LogArgument / pow2z q11EdgeS001G003082P06LogK)) = q11EdgeS001G003082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G003082P06LogY_exact : logCoordinate q11EdgeS001G003082P06LogDown = q11EdgeS001G003082P06LogY := by
  have hBridge1 : q11EdgeS001G003082P06LogDown = N3.frac (271551323695) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((271551323695 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-3326583249 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G003082P06LogDown - (1 : Rat)) = N3.frac (-3326583249) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((271551323695 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (546429230639 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G003082P06LogDown + (1 : Rat)) = N3.frac (546429230639) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-3326583249 : Int) * 274877906944 * (546429230639 : Int) = (-3326583249 : Int) * 274877906944 * (546429230639 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G003082P06LogDown - (1 : Rat)) / (q11EdgeS001G003082P06LogDown + (1 : Rat))) = N3.frac (-3326583249) (546429230639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G003082P06LogDown = ((q11EdgeS001G003082P06LogDown - (1 : Rat)) / (q11EdgeS001G003082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G003082P06LogDown = N3.frac (-3326583249) (546429230639) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt23 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-3326583249 : Int) * 546429230639 = (-3326583249 : Int) * 546429230639 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G003082P06LogDown = q11EdgeS001G003082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G003082P06LogH0 : Rat := ((83063962278799400942447260719640383117445076826839175944033844209692633139506123376377617898657795401418745569862725412 : Rat) / 83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035)
def q11EdgeS001G003082P06LogH1 : Rat := ((278194852093919580379046062120274935613551056836935088451939944460413308350849703882017754512131 : Rat) / 834565997375433671728450315027369800877369088341763967967568376758165322141620920391057563766505)
def q11EdgeS001G003082P06LogH2 : Rat := ((186342997678398674520523174273043593316809714623253036707248742272902432 : Rat) / 931690323170823550624576037378528922510739672592862946001897324675805635)
def q11EdgeS001G003082P06LogH3 : Rat := ((89155514955729991922836862450535477365785192261 : Rat) / 624070614681171888193794742924668164656556633287)
def q11EdgeS001G003082P06LogH4 : Rat := ((298593958224457887854140 : Rat) / 2687264136870565107134889)
def q11EdgeS001G003082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P06LogP1 : Rat := ((11066156112527396001 : Rat) / 298584904096729456348321)
def q11EdgeS001G003082P06LogP2 : Rat := ((122459811106827449504099162765870792001 : Rat) / 89152944954453126884827820417809737808079519041)
def q11EdgeS001G003082P06LogP3 : Rat := ((1355159387218768879920114499761115221454315215096030188001 : Rat) / 26619723519166387160702172496529397786021133502653227028625637847880161)
def q11EdgeS001G003082P06LogP4 : Rat := ((14996405336319859563180158362684405334469031469404764380518876364239005584001 : Rat) / 7948247594051749254556669666927331436927324650873942552072079778649193544205913527533881559681)
def q11EdgeS001G003082P06LogP5 : Rat := ((165952562578454473695817913612850767182146339868335909006706083994128707571707866517330796980001 : Rat) / 2373226745607002190898350866508580762221142982337503091468345979142557197531778253799621094257463046284503822285645601)
def q11EdgeS001G003082P06LogP6 : Rat := ((1836456964767149171462297771753670577060178693034060712966983605314049440290189273191857502467551267437507404376001 : Rat) / 708609680236860103791034192207763642814454912786368928223134330407899205245127690827095618469373369553793074044849214057083135475881417385921)
theorem q11EdgeS001G003082P06LogH6_exact : hsum (q11EdgeS001G003082P06LogY ^ 2) 6 0 = q11EdgeS001G003082P06LogH6 := by
  have hBridge1 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt2 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge6 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge8 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G003082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G003082P06LogH5_exact : hsum (q11EdgeS001G003082P06LogY ^ 2) 5 1 = q11EdgeS001G003082P06LogH5 := by
  have hBridge1 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt2 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge6 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge8 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11066156112527396001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 298584904096729456348321 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH6)) = q11EdgeS001G003082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P06LogY ^ 2) 5 0 q11EdgeS001G003082P06LogH6 q11EdgeS001G003082P06LogH5 q11EdgeS001G003082P06LogH6_exact hBridge32
theorem q11EdgeS001G003082P06LogH4_exact : hsum (q11EdgeS001G003082P06LogY ^ 2) 4 2 = q11EdgeS001G003082P06LogH4 := by
  have hBridge1 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt2 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge6 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge8 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P06LogH4 = N3.frac (298593958224457887854140) (2687264136870565107134889) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11066156112527396001 : Int) * (1 : Int) * (298584904096729456348321 : Int) = (1006014192047945091 : Int) * 298584904096729456348321 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH5) = N3.frac (1006014192047945091) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2687264136870565107134889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 298584904096729456348321 + (1006014192047945091 : Int) * 9) * (2687264136870565107134889 : Int) = (298593958224457887854140 : Int) * 9 * 298584904096729456348321 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH5)) = N3.frac (298593958224457887854140) (2687264136870565107134889) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2687264136870565107134889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2687264136870565107134889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (298593958224457887854140 : Int) * 2687264136870565107134889 = (298593958224457887854140 : Int) * 2687264136870565107134889 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH5)) = q11EdgeS001G003082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P06LogY ^ 2) 4 1 q11EdgeS001G003082P06LogH5 q11EdgeS001G003082P06LogH4 q11EdgeS001G003082P06LogH5_exact hBridge32
theorem q11EdgeS001G003082P06LogH3_exact : hsum (q11EdgeS001G003082P06LogY ^ 2) 3 3 = q11EdgeS001G003082P06LogH3 := by
  have hBridge1 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt2 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge6 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge8 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P06LogH3 = N3.frac (89155514955729991922836862450535477365785192261) (624070614681171888193794742924668164656556633287) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P06LogH4 = N3.frac (298593958224457887854140) (2687264136870565107134889) := rfl
  have hInt19 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2687264136870565107134889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (89152944954453126884827820417809737808079519041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11066156112527396001 : Int) * (298593958224457887854140 : Int) * (89152944954453126884827820417809737808079519041 : Int) = (367143039552148287006004675105651100810460 : Int) * 298584904096729456348321 * 2687264136870565107134889 := rfl
  have hBridge23 : ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH4) = N3.frac (367143039552148287006004675105651100810460) (89152944954453126884827820417809737808079519041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89152944954453126884827820417809737808079519041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (624070614681171888193794742924668164656556633287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 89152944954453126884827820417809737808079519041 + (367143039552148287006004675105651100810460 : Int) * 7) * (624070614681171888193794742924668164656556633287 : Int) = (89155514955729991922836862450535477365785192261 : Int) * 7 * 89152944954453126884827820417809737808079519041 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH4)) = N3.frac (89155514955729991922836862450535477365785192261) (624070614681171888193794742924668164656556633287) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (624070614681171888193794742924668164656556633287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (624070614681171888193794742924668164656556633287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (89155514955729991922836862450535477365785192261 : Int) * 624070614681171888193794742924668164656556633287 = (89155514955729991922836862450535477365785192261 : Int) * 624070614681171888193794742924668164656556633287 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH4)) = q11EdgeS001G003082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P06LogY ^ 2) 3 2 q11EdgeS001G003082P06LogH4 q11EdgeS001G003082P06LogH3 q11EdgeS001G003082P06LogH4_exact hBridge32
theorem q11EdgeS001G003082P06LogH2_exact : hsum (q11EdgeS001G003082P06LogY ^ 2) 2 4 = q11EdgeS001G003082P06LogH2 := by
  have hBridge1 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt2 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge6 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge8 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P06LogH2 = N3.frac (186342997678398674520523174273043593316809714623253036707248742272902432) (931690323170823550624576037378528922510739672592862946001897324675805635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P06LogH3 = N3.frac (89155514955729991922836862450535477365785192261) (624070614681171888193794742924668164656556633287) := rfl
  have hInt19 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (624070614681171888193794742924668164656556633287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186338064634164710124915207475705784502147934518572589200379464935161127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11066156112527396001 : Int) * (89155514955729991922836862450535477365785192261 : Int) * (186338064634164710124915207475705784502147934518572589200379464935161127 : Int) = (986608846792879121593359467561762932356020936089501373855467548261 : Int) * 298584904096729456348321 * 624070614681171888193794742924668164656556633287 := rfl
  have hBridge23 : ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH3) = N3.frac (986608846792879121593359467561762932356020936089501373855467548261) (186338064634164710124915207475705784502147934518572589200379464935161127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186338064634164710124915207475705784502147934518572589200379464935161127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (931690323170823550624576037378528922510739672592862946001897324675805635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 186338064634164710124915207475705784502147934518572589200379464935161127 + (986608846792879121593359467561762932356020936089501373855467548261 : Int) * 5) * (931690323170823550624576037378528922510739672592862946001897324675805635 : Int) = (186342997678398674520523174273043593316809714623253036707248742272902432 : Int) * 5 * 186338064634164710124915207475705784502147934518572589200379464935161127 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH3)) = N3.frac (186342997678398674520523174273043593316809714623253036707248742272902432) (931690323170823550624576037378528922510739672592862946001897324675805635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (931690323170823550624576037378528922510739672592862946001897324675805635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (931690323170823550624576037378528922510739672592862946001897324675805635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186342997678398674520523174273043593316809714623253036707248742272902432 : Int) * 931690323170823550624576037378528922510739672592862946001897324675805635 = (186342997678398674520523174273043593316809714623253036707248742272902432 : Int) * 931690323170823550624576037378528922510739672592862946001897324675805635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH3)) = q11EdgeS001G003082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P06LogY ^ 2) 2 3 q11EdgeS001G003082P06LogH3 q11EdgeS001G003082P06LogH2 q11EdgeS001G003082P06LogH3_exact hBridge32
theorem q11EdgeS001G003082P06LogH1_exact : hsum (q11EdgeS001G003082P06LogY ^ 2) 1 5 = q11EdgeS001G003082P06LogH1 := by
  have hBridge1 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt2 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge6 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge8 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P06LogH1 = N3.frac (278194852093919580379046062120274935613551056836935088451939944460413308350849703882017754512131) (834565997375433671728450315027369800877369088341763967967568376758165322141620920391057563766505) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P06LogH2 = N3.frac (186342997678398674520523174273043593316809714623253036707248742272902432) (931690323170823550624576037378528922510739672592862946001897324675805635) := rfl
  have hInt19 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (931690323170823550624576037378528922510739672592862946001897324675805635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (278188665791811223909483438342456600292456362780587989322522792252721774047206973463685854588835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11066156112527396001 : Int) * (186342997678398674520523174273043593316809714623253036707248742272902432 : Int) * (278188665791811223909483438342456600292456362780587989322522792252721774047206973463685854588835 : Int) = (2062100702785489854207925939445107031564685449033043139050735897178101214243472777299974432 : Int) * 298584904096729456348321 * 931690323170823550624576037378528922510739672592862946001897324675805635 := rfl
  have hBridge23 : ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH2) = N3.frac (2062100702785489854207925939445107031564685449033043139050735897178101214243472777299974432) (278188665791811223909483438342456600292456362780587989322522792252721774047206973463685854588835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (278188665791811223909483438342456600292456362780587989322522792252721774047206973463685854588835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (834565997375433671728450315027369800877369088341763967967568376758165322141620920391057563766505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 278188665791811223909483438342456600292456362780587989322522792252721774047206973463685854588835 + (2062100702785489854207925939445107031564685449033043139050735897178101214243472777299974432 : Int) * 3) * (834565997375433671728450315027369800877369088341763967967568376758165322141620920391057563766505 : Int) = (278194852093919580379046062120274935613551056836935088451939944460413308350849703882017754512131 : Int) * 3 * 278188665791811223909483438342456600292456362780587989322522792252721774047206973463685854588835 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH2)) = N3.frac (278194852093919580379046062120274935613551056836935088451939944460413308350849703882017754512131) (834565997375433671728450315027369800877369088341763967967568376758165322141620920391057563766505) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (834565997375433671728450315027369800877369088341763967967568376758165322141620920391057563766505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (834565997375433671728450315027369800877369088341763967967568376758165322141620920391057563766505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (278194852093919580379046062120274935613551056836935088451939944460413308350849703882017754512131 : Int) * 834565997375433671728450315027369800877369088341763967967568376758165322141620920391057563766505 = (278194852093919580379046062120274935613551056836935088451939944460413308350849703882017754512131 : Int) * 834565997375433671728450315027369800877369088341763967967568376758165322141620920391057563766505 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH2)) = q11EdgeS001G003082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P06LogY ^ 2) 1 4 q11EdgeS001G003082P06LogH2 q11EdgeS001G003082P06LogH1 q11EdgeS001G003082P06LogH2_exact hBridge32
theorem q11EdgeS001G003082P06LogH0_exact : hsum (q11EdgeS001G003082P06LogY ^ 2) 0 6 = q11EdgeS001G003082P06LogH0 := by
  have hBridge1 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt2 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge6 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge8 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G003082P06LogH0 = N3.frac (83063962278799400942447260719640383117445076826839175944033844209692633139506123376377617898657795401418745569862725412) (83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G003082P06LogH1 = N3.frac (278194852093919580379046062120274935613551056836935088451939944460413308350849703882017754512131) (834565997375433671728450315027369800877369088341763967967568376758165322141620920391057563766505) := rfl
  have hInt19 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (834565997375433671728450315027369800877369088341763967967568376758165322141620920391057563766505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11066156112527396001 : Int) * (278194852093919580379046062120274935613551056836935088451939944460413308350849703882017754512131 : Int) * (83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035 : Int) = (1026182554324261004980391840056439705072445026567742641734939703131225893884493390879599646588781461111789865129377 : Int) * 298584904096729456348321 * 834565997375433671728450315027369800877369088341763967967568376758165322141620920391057563766505 := rfl
  have hBridge23 : ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH1) = N3.frac (1026182554324261004980391840056439705072445026567742641734939703131225893884493390879599646588781461111789865129377) (83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035 + (1026182554324261004980391840056439705072445026567742641734939703131225893884493390879599646588781461111789865129377 : Int) * 1) * (83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035 : Int) = (83063962278799400942447260719640383117445076826839175944033844209692633139506123376377617898657795401418745569862725412 : Int) * 1 * 83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH1)) = N3.frac (83063962278799400942447260719640383117445076826839175944033844209692633139506123376377617898657795401418745569862725412) (83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83063962278799400942447260719640383117445076826839175944033844209692633139506123376377617898657795401418745569862725412 : Int) * 83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035 = (83063962278799400942447260719640383117445076826839175944033844209692633139506123376377617898657795401418745569862725412 : Int) * 83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G003082P06LogY ^ 2) * q11EdgeS001G003082P06LogH1)) = q11EdgeS001G003082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G003082P06LogY ^ 2) 0 5 q11EdgeS001G003082P06LogH1 q11EdgeS001G003082P06LogH0 q11EdgeS001G003082P06LogH1_exact hBridge32
theorem q11EdgeS001G003082P06LogP0_exact : (q11EdgeS001G003082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P06LogP0 := by
  have hBridge1 : q11EdgeS001G003082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G003082P06LogP1_exact : (q11EdgeS001G003082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P06LogP1 := by
  have hBridge1 : q11EdgeS001G003082P06LogP1 = N3.frac (11066156112527396001) (298584904096729456348321) := rfl
  have hBridge2 : q11EdgeS001G003082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt4 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge8 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge10 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11066156112527396001 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 1 * 298584904096729456348321 := rfl
  have hBridge15 : (q11EdgeS001G003082P06LogP0 * (q11EdgeS001G003082P06LogY ^ 2)) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11066156112527396001 : Int) * 298584904096729456348321 = (11066156112527396001 : Int) * 298584904096729456348321 := rfl
  have hBridge19 : (q11EdgeS001G003082P06LogP0 * (q11EdgeS001G003082P06LogY ^ 2)) = q11EdgeS001G003082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P06LogY ^ 2) 0 q11EdgeS001G003082P06LogP0 q11EdgeS001G003082P06LogP1 q11EdgeS001G003082P06LogP0_exact hBridge19
theorem q11EdgeS001G003082P06LogP2_exact : (q11EdgeS001G003082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P06LogP2 := by
  have hBridge1 : q11EdgeS001G003082P06LogP2 = N3.frac (122459811106827449504099162765870792001) (89152944954453126884827820417809737808079519041) := rfl
  have hBridge2 : q11EdgeS001G003082P06LogP1 = N3.frac (11066156112527396001) (298584904096729456348321) := rfl
  have hBridge3 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt4 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge8 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge10 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge9.trans hBridge8
  have hInt11 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89152944954453126884827820417809737808079519041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11066156112527396001 : Int) * (11066156112527396001 : Int) * (89152944954453126884827820417809737808079519041 : Int) = (122459811106827449504099162765870792001 : Int) * 298584904096729456348321 * 298584904096729456348321 := rfl
  have hBridge15 : (q11EdgeS001G003082P06LogP1 * (q11EdgeS001G003082P06LogY ^ 2)) = N3.frac (122459811106827449504099162765870792001) (89152944954453126884827820417809737808079519041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89152944954453126884827820417809737808079519041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89152944954453126884827820417809737808079519041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122459811106827449504099162765870792001 : Int) * 89152944954453126884827820417809737808079519041 = (122459811106827449504099162765870792001 : Int) * 89152944954453126884827820417809737808079519041 := rfl
  have hBridge19 : (q11EdgeS001G003082P06LogP1 * (q11EdgeS001G003082P06LogY ^ 2)) = q11EdgeS001G003082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P06LogY ^ 2) 1 q11EdgeS001G003082P06LogP1 q11EdgeS001G003082P06LogP2 q11EdgeS001G003082P06LogP1_exact hBridge19
theorem q11EdgeS001G003082P06LogP3_exact : (q11EdgeS001G003082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P06LogP3 := by
  have hBridge1 : q11EdgeS001G003082P06LogP3 = N3.frac (1355159387218768879920114499761115221454315215096030188001) (26619723519166387160702172496529397786021133502653227028625637847880161) := rfl
  have hBridge2 : q11EdgeS001G003082P06LogP2 = N3.frac (122459811106827449504099162765870792001) (89152944954453126884827820417809737808079519041) := rfl
  have hBridge3 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt4 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge8 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge10 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge9.trans hBridge8
  have hInt11 : (89152944954453126884827820417809737808079519041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26619723519166387160702172496529397786021133502653227028625637847880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122459811106827449504099162765870792001 : Int) * (11066156112527396001 : Int) * (26619723519166387160702172496529397786021133502653227028625637847880161 : Int) = (1355159387218768879920114499761115221454315215096030188001 : Int) * 89152944954453126884827820417809737808079519041 * 298584904096729456348321 := rfl
  have hBridge15 : (q11EdgeS001G003082P06LogP2 * (q11EdgeS001G003082P06LogY ^ 2)) = N3.frac (1355159387218768879920114499761115221454315215096030188001) (26619723519166387160702172496529397786021133502653227028625637847880161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26619723519166387160702172496529397786021133502653227028625637847880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26619723519166387160702172496529397786021133502653227028625637847880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1355159387218768879920114499761115221454315215096030188001 : Int) * 26619723519166387160702172496529397786021133502653227028625637847880161 = (1355159387218768879920114499761115221454315215096030188001 : Int) * 26619723519166387160702172496529397786021133502653227028625637847880161 := rfl
  have hBridge19 : (q11EdgeS001G003082P06LogP2 * (q11EdgeS001G003082P06LogY ^ 2)) = q11EdgeS001G003082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P06LogY ^ 2) 2 q11EdgeS001G003082P06LogP2 q11EdgeS001G003082P06LogP3 q11EdgeS001G003082P06LogP2_exact hBridge19
theorem q11EdgeS001G003082P06LogP4_exact : (q11EdgeS001G003082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P06LogP4 := by
  have hBridge1 : q11EdgeS001G003082P06LogP4 = N3.frac (14996405336319859563180158362684405334469031469404764380518876364239005584001) (7948247594051749254556669666927331436927324650873942552072079778649193544205913527533881559681) := rfl
  have hBridge2 : q11EdgeS001G003082P06LogP3 = N3.frac (1355159387218768879920114499761115221454315215096030188001) (26619723519166387160702172496529397786021133502653227028625637847880161) := rfl
  have hBridge3 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt4 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge8 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge10 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge9.trans hBridge8
  have hInt11 : (26619723519166387160702172496529397786021133502653227028625637847880161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7948247594051749254556669666927331436927324650873942552072079778649193544205913527533881559681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1355159387218768879920114499761115221454315215096030188001 : Int) * (11066156112527396001 : Int) * (7948247594051749254556669666927331436927324650873942552072079778649193544205913527533881559681 : Int) = (14996405336319859563180158362684405334469031469404764380518876364239005584001 : Int) * 26619723519166387160702172496529397786021133502653227028625637847880161 * 298584904096729456348321 := rfl
  have hBridge15 : (q11EdgeS001G003082P06LogP3 * (q11EdgeS001G003082P06LogY ^ 2)) = N3.frac (14996405336319859563180158362684405334469031469404764380518876364239005584001) (7948247594051749254556669666927331436927324650873942552072079778649193544205913527533881559681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7948247594051749254556669666927331436927324650873942552072079778649193544205913527533881559681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7948247594051749254556669666927331436927324650873942552072079778649193544205913527533881559681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14996405336319859563180158362684405334469031469404764380518876364239005584001 : Int) * 7948247594051749254556669666927331436927324650873942552072079778649193544205913527533881559681 = (14996405336319859563180158362684405334469031469404764380518876364239005584001 : Int) * 7948247594051749254556669666927331436927324650873942552072079778649193544205913527533881559681 := rfl
  have hBridge19 : (q11EdgeS001G003082P06LogP3 * (q11EdgeS001G003082P06LogY ^ 2)) = q11EdgeS001G003082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P06LogY ^ 2) 3 q11EdgeS001G003082P06LogP3 q11EdgeS001G003082P06LogP4 q11EdgeS001G003082P06LogP3_exact hBridge19
theorem q11EdgeS001G003082P06LogP5_exact : (q11EdgeS001G003082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P06LogP5 := by
  have hBridge1 : q11EdgeS001G003082P06LogP5 = N3.frac (165952562578454473695817913612850767182146339868335909006706083994128707571707866517330796980001) (2373226745607002190898350866508580762221142982337503091468345979142557197531778253799621094257463046284503822285645601) := rfl
  have hBridge2 : q11EdgeS001G003082P06LogP4 = N3.frac (14996405336319859563180158362684405334469031469404764380518876364239005584001) (7948247594051749254556669666927331436927324650873942552072079778649193544205913527533881559681) := rfl
  have hBridge3 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt4 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge8 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge10 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge9.trans hBridge8
  have hInt11 : (7948247594051749254556669666927331436927324650873942552072079778649193544205913527533881559681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2373226745607002190898350866508580762221142982337503091468345979142557197531778253799621094257463046284503822285645601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14996405336319859563180158362684405334469031469404764380518876364239005584001 : Int) * (11066156112527396001 : Int) * (2373226745607002190898350866508580762221142982337503091468345979142557197531778253799621094257463046284503822285645601 : Int) = (165952562578454473695817913612850767182146339868335909006706083994128707571707866517330796980001 : Int) * 7948247594051749254556669666927331436927324650873942552072079778649193544205913527533881559681 * 298584904096729456348321 := rfl
  have hBridge15 : (q11EdgeS001G003082P06LogP4 * (q11EdgeS001G003082P06LogY ^ 2)) = N3.frac (165952562578454473695817913612850767182146339868335909006706083994128707571707866517330796980001) (2373226745607002190898350866508580762221142982337503091468345979142557197531778253799621094257463046284503822285645601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2373226745607002190898350866508580762221142982337503091468345979142557197531778253799621094257463046284503822285645601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2373226745607002190898350866508580762221142982337503091468345979142557197531778253799621094257463046284503822285645601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (165952562578454473695817913612850767182146339868335909006706083994128707571707866517330796980001 : Int) * 2373226745607002190898350866508580762221142982337503091468345979142557197531778253799621094257463046284503822285645601 = (165952562578454473695817913612850767182146339868335909006706083994128707571707866517330796980001 : Int) * 2373226745607002190898350866508580762221142982337503091468345979142557197531778253799621094257463046284503822285645601 := rfl
  have hBridge19 : (q11EdgeS001G003082P06LogP4 * (q11EdgeS001G003082P06LogY ^ 2)) = q11EdgeS001G003082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P06LogY ^ 2) 4 q11EdgeS001G003082P06LogP4 q11EdgeS001G003082P06LogP5 q11EdgeS001G003082P06LogP4_exact hBridge19
theorem q11EdgeS001G003082P06LogP6_exact : (q11EdgeS001G003082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P06LogP6 := by
  have hBridge1 : q11EdgeS001G003082P06LogP6 = N3.frac (1836456964767149171462297771753670577060178693034060712966983605314049440290189273191857502467551267437507404376001) (708609680236860103791034192207763642814454912786368928223134330407899205245127690827095618469373369553793074044849214057083135475881417385921) := rfl
  have hBridge2 : q11EdgeS001G003082P06LogP5 = N3.frac (165952562578454473695817913612850767182146339868335909006706083994128707571707866517330796980001) (2373226745607002190898350866508580762221142982337503091468345979142557197531778253799621094257463046284503822285645601) := rfl
  have hBridge3 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hInt4 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge8 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge10 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge9.trans hBridge8
  have hInt11 : (2373226745607002190898350866508580762221142982337503091468345979142557197531778253799621094257463046284503822285645601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (708609680236860103791034192207763642814454912786368928223134330407899205245127690827095618469373369553793074044849214057083135475881417385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (165952562578454473695817913612850767182146339868335909006706083994128707571707866517330796980001 : Int) * (11066156112527396001 : Int) * (708609680236860103791034192207763642814454912786368928223134330407899205245127690827095618469373369553793074044849214057083135475881417385921 : Int) = (1836456964767149171462297771753670577060178693034060712966983605314049440290189273191857502467551267437507404376001 : Int) * 2373226745607002190898350866508580762221142982337503091468345979142557197531778253799621094257463046284503822285645601 * 298584904096729456348321 := rfl
  have hBridge15 : (q11EdgeS001G003082P06LogP5 * (q11EdgeS001G003082P06LogY ^ 2)) = N3.frac (1836456964767149171462297771753670577060178693034060712966983605314049440290189273191857502467551267437507404376001) (708609680236860103791034192207763642814454912786368928223134330407899205245127690827095618469373369553793074044849214057083135475881417385921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (708609680236860103791034192207763642814454912786368928223134330407899205245127690827095618469373369553793074044849214057083135475881417385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (708609680236860103791034192207763642814454912786368928223134330407899205245127690827095618469373369553793074044849214057083135475881417385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1836456964767149171462297771753670577060178693034060712966983605314049440290189273191857502467551267437507404376001 : Int) * 708609680236860103791034192207763642814454912786368928223134330407899205245127690827095618469373369553793074044849214057083135475881417385921 = (1836456964767149171462297771753670577060178693034060712966983605314049440290189273191857502467551267437507404376001 : Int) * 708609680236860103791034192207763642814454912786368928223134330407899205245127690827095618469373369553793074044849214057083135475881417385921 := rfl
  have hBridge19 : (q11EdgeS001G003082P06LogP5 * (q11EdgeS001G003082P06LogY ^ 2)) = q11EdgeS001G003082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P06LogY ^ 2) 5 q11EdgeS001G003082P06LogP5 q11EdgeS001G003082P06LogP6 q11EdgeS001G003082P06LogP5_exact hBridge19
def q11EdgeS001G003082P06LogPositive : QI := ⟨((187183969835 : Rat) / 274877906944), ((374367939671 : Rat) / 549755813888)⟩
theorem q11EdgeS001G003082P06LogPositive_exact : logPos q11EdgeS001G003082P06LogArgument q11EdgeS001G003082P06LogK = q11EdgeS001G003082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G003082P06LogArgument q11EdgeS001G003082P06LogK q11EdgeS001G003082P06LogDown q11EdgeS001G003082P06LogUp q11EdgeS001G003082P06LogY q11EdgeS001G003082P06LogH0 q11EdgeS001G003082P06LogP6 q11EdgeS001G003082P06LogPositive
    q11EdgeS001G003082P06LogDown_exact q11EdgeS001G003082P06LogUp_exact q11EdgeS001G003082P06LogY_exact q11EdgeS001G003082P06LogH0_exact q11EdgeS001G003082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P06LogDown = N3.frac (271551323695) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G003082P06LogUp = N3.frac (1086205294781) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G003082P06LogY = N3.frac (-3326583249) (546429230639) := rfl
  have hBridge7 : q11EdgeS001G003082P06LogH0 = N3.frac (83063962278799400942447260719640383117445076826839175944033844209692633139506123376377617898657795401418745569862725412) (83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035) := rfl
  have hBridge8 : q11EdgeS001G003082P06LogP6 = N3.frac (1836456964767149171462297771753670577060178693034060712966983605314049440290189273191857502467551267437507404376001) (708609680236860103791034192207763642814454912786368928223134330407899205245127690827095618469373369553793074044849214057083135475881417385921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (271551323695 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271551323694 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G003082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (546429230639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 546429230638 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-3326583249 : Int) * 1 < (0 : Int) * 546429230639 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3326583248 rfl
  have hBridge16 : q11EdgeS001G003082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G003082P06LogY) = N3.frac (3326583249) (546429230639) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-3326583249) (546429230639))
  have hInt18 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-3326583249 : Int) * (83063962278799400942447260719640383117445076826839175944033844209692633139506123376377617898657795401418745569862725412 : Int) * (45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365 : Int) = (-276319185512221955006379870575891383782435192249681276312386747637039156840583350156785106000197601765628829847298301585045823588 : Int) * 546429230639 * 83062936096245076681442280327800326677740004381812608201392109269989501913612238882986738299011206619957633779997596035 := rfl
  have hBridge22 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogH0) = N3.frac (-276319185512221955006379870575891383782435192249681276312386747637039156840583350156785106000197601765628829847298301585045823588) (45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-276319185512221955006379870575891383782435192249681276312386747637039156840583350156785106000197601765628829847298301585045823588 : Int) * (45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365 : Int) = (-552638371024443910012759741151782767564870384499362552624773495274078313681166700313570212000395203531257659694596603170091647176 : Int) * 1 * 45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogH0)) = N3.frac (-552638371024443910012759741151782767564870384499362552624773495274078313681166700313570212000395203531257659694596603170091647176) (45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (708609680236860103791034192207763642814454912786368928223134330407899205245127690827095618469373369553793074044849214057083135475881417385921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (387205042395175269803608500874231136185858598622009417215382305485936785770354677501964516375107569109714176174533715817975761546547690042585650580433519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3326583249 : Int) * (1836456964767149171462297771753670577060178693034060712966983605314049440290189273191857502467551267437507404376001 : Int) * (387205042395175269803608500874231136185858598622009417215382305485936785770354677501964516375107569109714176174533715817975761546547690042585650580433519 : Int) = (6109126976503781619270708602565785895912554105193819354204964751495344252427169335239517930903532212306331285710674224207249 : Int) * 546429230639 * 708609680236860103791034192207763642814454912786368928223134330407899205245127690827095618469373369553793074044849214057083135475881417385921 := rfl
  have hBridge32 : ((-q11EdgeS001G003082P06LogY) * q11EdgeS001G003082P06LogP6) = N3.frac (6109126976503781619270708602565785895912554105193819354204964751495344252427169335239517930903532212306331285710674224207249) (387205042395175269803608500874231136185858598622009417215382305485936785770354677501964516375107569109714176174533715817975761546547690042585650580433519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (546429230639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-3326583249 : Int) * (-3326583249 : Int) * (298584904096729456348321 : Int) = (11066156112527396001 : Int) * 546429230639 * 546429230639 := rfl
  have hBridge37 : (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) = N3.frac (11066156112527396001) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G003082P06LogY ^ 2) = (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogY) := pow_two q11EdgeS001G003082P06LogY
  have hBridge39 : (q11EdgeS001G003082P06LogY ^ 2) = N3.frac (11066156112527396001) (298584904096729456348321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 298584904096729456348321 - (11066156112527396001 : Int) * 1) * (298584904096729456348321 : Int) = (298573837940616928952320 : Int) * 1 * 298584904096729456348321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G003082P06LogY ^ 2)) = N3.frac (298573837940616928952320) (298584904096729456348321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (387205042395175269803608500874231136185858598622009417215382305485936785770354677501964516375107569109714176174533715817975761546547690042585650580433519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (298584904096729456348321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (387190691798785726034392559685251457439492134137499168680966800575046882790116782383100342348165045102362574082351477496996046295735353003921222643220480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (298573837940616928952320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6109126976503781619270708602565785895912554105193819354204964751495344252427169335239517930903532212306331285710674224207249 : Int) * 298584904096729456348321 * (387190691798785726034392559685251457439492134137499168680966800575046882790116782383100342348165045102362574082351477496996046295735353003921222643220480 : Int) = (6109126976503781619270708602565785895912554105193819354204964751495344252427169335239517930903532212306331285710674224207249 : Int) * 387205042395175269803608500874231136185858598622009417215382305485936785770354677501964516375107569109714176174533715817975761546547690042585650580433519 * (298573837940616928952320 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G003082P06LogY) * q11EdgeS001G003082P06LogP6) / ((1 : Rat) - (q11EdgeS001G003082P06LogY ^ 2))) = N3.frac (6109126976503781619270708602565785895912554105193819354204964751495344252427169335239517930903532212306331285710674224207249) (387190691798785726034392559685251457439492134137499168680966800575046882790116782383100342348165045102362574082351477496996046295735353003921222643220480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (387190691798785726034392559685251457439492134137499168680966800575046882790116782383100342348165045102362574082351477496996046295735353003921222643220480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (193595345899392863017196279842625728719746067068749584340483400287523441395058391191550171174082522551181287041175738748498023147867676501960611321610240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6109126976503781619270708602565785895912554105193819354204964751495344252427169335239517930903532212306331285710674224207249 : Int) * (193595345899392863017196279842625728719746067068749584340483400287523441395058391191550171174082522551181287041175738748498023147867676501960611321610240 : Int) = (6109126976503781619270708602565785895912554105193819354204964751495344252427169335239517930903532212306331285710674224207249 : Int) * 1 * 387190691798785726034392559685251457439492134137499168680966800575046882790116782383100342348165045102362574082351477496996046295735353003921222643220480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G003082P06LogY) * q11EdgeS001G003082P06LogP6) / ((1 : Rat) - (q11EdgeS001G003082P06LogY ^ 2)))) = N3.frac (6109126976503781619270708602565785895912554105193819354204964751495344252427169335239517930903532212306331285710674224207249) (193595345899392863017196279842625728719746067068749584340483400287523441395058391191550171174082522551181287041175738748498023147867676501960611321610240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G003082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G003082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G003082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G003082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1086205294781 : Int) * 274877906944 - (271551323695 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G003082P06LogUp - q11EdgeS001G003082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086205294780 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (271551323695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (1086205294780 : Int) = (1 : Int) * 1099511627776 * (271551323695 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G003082P06LogUp - q11EdgeS001G003082P06LogDown) / q11EdgeS001G003082P06LogDown) = N3.frac (1) (1086205294780) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (193595345899392863017196279842625728719746067068749584340483400287523441395058391191550171174082522551181287041175738748498023147867676501960611321610240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (271033484259150008224074791779676020207644493896249418076676760402532817953081747668170239643715531571653801857646034247897232407014747102744855850254336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-552638371024443910012759741151782767564870384499362552624773495274078313681166700313570212000395203531257659694596603170091647176 : Int) * 193595345899392863017196279842625728719746067068749584340483400287523441395058391191550171174082522551181287041175738748498023147867676501960611321610240 - (6109126976503781619270708602565785895912554105193819354204964751495344252427169335239517930903532212306331285710674224207249 : Int) * 45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365) * (271033484259150008224074791779676020207644493896249418076676760402532817953081747668170239643715531571653801857646034247897232407014747102744855850254336 : Int) = (-3300067188600376927560352246819248031304073114009235811284892864566948881079864952184178935204625213427301155622898064083921023077532561756757369223115 : Int) * 45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365 * 193595345899392863017196279842625728719746067068749584340483400287523441395058391191550171174082522551181287041175738748498023147867676501960611321610240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P06LogY) * q11EdgeS001G003082P06LogP6) / ((1 : Rat) - (q11EdgeS001G003082P06LogY ^ 2))))) = N3.frac (-3300067188600376927560352246819248031304073114009235811284892864566948881079864952184178935204625213427301155622898064083921023077532561756757369223115) (271033484259150008224074791779676020207644493896249418076676760402532817953081747668170239643715531571653801857646034247897232407014747102744855850254336) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G003082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (271033484259150008224074791779676020207644493896249418076676760402532817953081747668170239643715531571653801857646034247897232407014747102744855850254336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (129238836412024501907384296312177667716810461948513707197512035561815651871243356546483154126985326562716389588187234043072334483630536605236461568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3300067188600376927560352246819248031304073114009235811284892864566948881079864952184178935204625213427301155622898064083921023077532561756757369223115 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 271033484259150008224074791779676020207644493896249418076676760402532817953081747668170239643715531571653801857646034247897232407014747102744855850254336) * (129238836412024501907384296312177667716810461948513707197512035561815651871243356546483154126985326562716389588187234043072334483630536605236461568000000000000000000000 : Int) = (88007940417751201951881050182723055191454057455009413542116344299667024791355864034993596182112552307699600555277601433092825214315007349342270837123705330013373751481 : Int) * 271033484259150008224074791779676020207644493896249418076676760402532817953081747668170239643715531571653801857646034247897232407014747102744855850254336 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P06LogY) * q11EdgeS001G003082P06LogP6) / ((1 : Rat) - (q11EdgeS001G003082P06LogY ^ 2))))) + ((q11EdgeS001G003082P06LogK : Rat) * L2.lo)) = N3.frac (88007940417751201951881050182723055191454057455009413542116344299667024791355864034993596182112552307699600555277601433092825214315007349342270837123705330013373751481) (129238836412024501907384296312177667716810461948513707197512035561815651871243356546483154126985326562716389588187234043072334483630536605236461568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (193595345899392863017196279842625728719746067068749584340483400287523441395058391191550171174082522551181287041175738748498023147867676501960611321610240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1355167421295750041120373958898380101038222469481247090383383802012664089765408738340851198218577657858269009288230171239486162035073735513724279251271680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-552638371024443910012759741151782767564870384499362552624773495274078313681166700313570212000395203531257659694596603170091647176 : Int) * 193595345899392863017196279842625728719746067068749584340483400287523441395058391191550171174082522551181287041175738748498023147867676501960611321610240 + (6109126976503781619270708602565785895912554105193819354204964751495344252427169335239517930903532212306331285710674224207249 : Int) * 45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365) * (1355167421295750041120373958898380101038222469481247090383383802012664089765408738340851198218577657858269009288230171239486162035073735513724279251271680 : Int) = (-16500335943001884637801761148568462485467422900256258620503461780058986932685853802051388155088306533156135084761239287770154143099024808834347707214089 : Int) * 45388016265687619307832064528405697229730337481626352303756631837165783462261953934204724155168729167782513489179003788674566916365 * 193595345899392863017196279842625728719746067068749584340483400287523441395058391191550171174082522551181287041175738748498023147867676501960611321610240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P06LogY) * q11EdgeS001G003082P06LogP6) / ((1 : Rat) - (q11EdgeS001G003082P06LogY ^ 2))))) = N3.frac (-16500335943001884637801761148568462485467422900256258620503461780058986932685853802051388155088306533156135084761239287770154143099024808834347707214089) (1355167421295750041120373958898380101038222469481247090383383802012664089765408738340851198218577657858269009288230171239486162035073735513724279251271680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1355167421295750041120373958898380101038222469481247090383383802012664089765408738340851198218577657858269009288230171239486162035073735513724279251271680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086205294780 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1355167421295750041120373958898380101038222469481247090383383802012664089765408738340851198218577657858269009288230171239486162035073735513724279251271680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-16500335943001884637801761148568462485467422900256258620503461780058986932685853802051388155088306533156135084761239287770154143099024808834347707214089 : Int) * 1086205294780 + (1 : Int) * 1355167421295750041120373958898380101038222469481247090383383802012664089765408738340851198218577657858269009288230171239486162035073735513724279251271680) * (1355167421295750041120373958898380101038222469481247090383383802012664089765408738340851198218577657858269009288230171239486162035073735513724279251271680 : Int) = (-16500335941754268346656517168541346493085572451476933190854641402225969385909921403327338604160512446659169189481193257199257047660833704240739757140233 : Int) * 1355167421295750041120373958898380101038222469481247090383383802012664089765408738340851198218577657858269009288230171239486162035073735513724279251271680 * 1086205294780 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P06LogY) * q11EdgeS001G003082P06LogP6) / ((1 : Rat) - (q11EdgeS001G003082P06LogY ^ 2))))) + ((q11EdgeS001G003082P06LogUp - q11EdgeS001G003082P06LogDown) / q11EdgeS001G003082P06LogDown)) = N3.frac (-16500335941754268346656517168541346493085572451476933190854641402225969385909921403327338604160512446659169189481193257199257047660833704240739757140233) (1355167421295750041120373958898380101038222469481247090383383802012664089765408738340851198218577657858269009288230171239486162035073735513724279251271680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G003082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1355167421295750041120373958898380101038222469481247090383383802012664089765408738340851198218577657858269009288230171239486162035073735513724279251271680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (129238836412024501907384296312177667716810461948513707197512035561815651871243356546483154126985326562716389588187234043072334483630536605236461568000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-16500335941754268346656517168541346493085572451476933190854641402225969385909921403327338604160512446659169189481193257199257047660833704240739757140233 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1355167421295750041120373958898380101038222469481247090383383802012664089765408738340851198218577657858269009288230171239486162035073735513724279251271680) * (129238836412024501907384296312177667716810461948513707197512035561815651871243356546483154126985326562716389588187234043072334483630536605236461568000000000000000000000 : Int) = (88007940417870183913369813180049967471017500360193932925223343257309582136734051897352282644670156368713603144203141853727916717173651765749143896492832196879840681799 : Int) * 1355167421295750041120373958898380101038222469481247090383383802012664089765408738340851198218577657858269009288230171239486162035073735513724279251271680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P06LogY) * q11EdgeS001G003082P06LogP6) / ((1 : Rat) - (q11EdgeS001G003082P06LogY ^ 2))))) + ((q11EdgeS001G003082P06LogUp - q11EdgeS001G003082P06LogDown) / q11EdgeS001G003082P06LogDown)) + ((q11EdgeS001G003082P06LogK : Rat) * L2.hi)) = N3.frac (88007940417870183913369813180049967471017500360193932925223343257309582136734051897352282644670156368713603144203141853727916717173651765749143896492832196879840681799) (129238836412024501907384296312177667716810461948513707197512035561815651871243356546483154126985326562716389588187234043072334483630536605236461568000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (129238836412024501907384296312177667716810461948513707197512035561815651871243356546483154126985326562716389588187234043072334483630536605236461568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748735879340 : Int) * 129238836412024501907384296312177667716810461948513707197512035561815651871243356546483154126985326562716389588187234043072334483630536605236461568000000000000000000000 ≤ (88007940417751201951881050182723055191454057455009413542116344299667024791355864034993596182112552307699600555277601433092825214315007349342270837123705330013373751481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99269518242353572928703457503126709545207804523018646291956132343921816234534374165482815068217407216879861450694810670435126702942790343544212159571841340346000736256 rfl
  have hInt115 : (88007940417751201951881050182723055191454057455009413542116344299667024791355864034993596182112552307699600555277601433092825214315007349342270837123705330013373751481 : Int) * 1099511627776 < ((748735879340 : Int)+1) * 129238836412024501907384296312177667716810461948513707197512035561815651871243356546483154126985326562716389588187234043072334483630536605236461568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29969318169670928978680838809050958171602657425495060905555903217893835636708982381000339058767919345836528137492423372637207780687746261692249408428158659653999263743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P06LogY) * q11EdgeS001G003082P06LogP6) / ((1 : Rat) - (q11EdgeS001G003082P06LogY ^ 2))))) + ((q11EdgeS001G003082P06LogK : Rat) * L2.lo))) = N3.frac (748735879340) 1099511627776 := root129_rdn_cert (748735879340 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (129238836412024501907384296312177667716810461948513707197512035561815651871243356546483154126985326562716389588187234043072334483630536605236461568000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748735879342 : Int)-1) * 129238836412024501907384296312177667716810461948513707197512035561815651871243356546483154126985326562716389588187234043072334483630536605236461568000000000000000000000 < (88007940417870183913369813180049967471017500360193932925223343257309582136734051897352282644670156368713603144203141853727916717173651765749143896492832196879840681799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100852731982820218544909218505712929170666679130704719390347599170302931230416208838926178233246088332762610615480774642177071735606812359457519619775736324364146049023 rfl
  have hInt119 : (88007940417870183913369813180049967471017500360193932925223343257309582136734051897352282644670156368713603144203141853727916717173651765749143896492832196879840681799 : Int) * 1099511627776 ≤ (748735879342 : Int) * 129238836412024501907384296312177667716810461948513707197512035561815651871243356546483154126985326562716389588187234043072334483630536605236461568000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28386104429204283362475077806464738546143782817808987807164436391512720640827147707556975893739238229953778972706459400895262748023724245778941948224263675635853950976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P06LogY) * q11EdgeS001G003082P06LogP6) / ((1 : Rat) - (q11EdgeS001G003082P06LogY ^ 2))))) + ((q11EdgeS001G003082P06LogUp - q11EdgeS001G003082P06LogDown) / q11EdgeS001G003082P06LogDown)) + ((q11EdgeS001G003082P06LogK : Rat) * L2.hi))) = N3.frac (748735879342) 1099511627776 := root129_rup_cert (748735879342 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G003082P06LogPositive.lo = N3.frac (187183969835) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G003082P06LogPositive.hi = N3.frac (374367939671) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748735879340 : Int) * 274877906944 = (187183969835 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G003082P06LogY) * q11EdgeS001G003082P06LogP6) / ((1 : Rat) - (q11EdgeS001G003082P06LogY ^ 2))))) + ((q11EdgeS001G003082P06LogK : Rat) * L2.lo))) = q11EdgeS001G003082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748735879342 : Int) * 549755813888 = (374367939671 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G003082P06LogY * q11EdgeS001G003082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G003082P06LogY) * q11EdgeS001G003082P06LogP6) / ((1 : Rat) - (q11EdgeS001G003082P06LogY ^ 2))))) + ((q11EdgeS001G003082P06LogUp - q11EdgeS001G003082P06LogDown) / q11EdgeS001G003082P06LogDown)) + ((q11EdgeS001G003082P06LogK : Rat) * L2.hi))) = q11EdgeS001G003082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G003082P06LogValue : QI := ⟨((187183969835 : Rat) / 274877906944), ((374367939671 : Rat) / 549755813888)⟩
theorem q11EdgeS001G003082P06LogValue_exact : logI q11EdgeS001G003082P06LogArgument = q11EdgeS001G003082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G003082P06LogArgument q11EdgeS001G003082P06LogK q11EdgeS001G003082P06LogPositive q11EdgeS001G003082P06LogValue q11EdgeS001G003082P06LogK_exact q11EdgeS001G003082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P06LogArgument = N3.frac (193378945460415736368462714494513317230721) (97873947090131540135292816171918025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97873947090131540135292816171918025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97873947090131540135292816171918024999999 rfl
  have hInt7 : (0 : Int) * 97873947090131540135292816171918025000000 < (193378945460415736368462714494513317230721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193378945460415736368462714494513317230720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G003082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P06LogPositive.lo = N3.frac (187183969835) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G003082P06LogPositive.hi = N3.frac (374367939671) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G003082P06LogValue.lo = N3.frac (187183969835) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G003082P06LogValue.hi = N3.frac (374367939671) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187183969835 : Int) * 274877906944 = (187183969835 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G003082P06LogPositive.lo = q11EdgeS001G003082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (374367939671 : Int) * 549755813888 = (374367939671 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G003082P06LogPositive.hi = q11EdgeS001G003082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G003082P06AtanMagnitude : Rat := ((439099590716780778561 : Rat) / 23885034912500000000)
def q11EdgeS001G003082P06AtanReduced : Rat := ((23885034912500000000 : Rat) / 439099590716780778561)
def q11EdgeS001G003082P06AtanRatio : Rat := ((23885034912500000000 : Rat) / 439099590716780778561)
def q11EdgeS001G003082P06AtanDown : Rat := ((59808467535 : Rat) / 1099511627776)
def q11EdgeS001G003082P06AtanUp : Rat := ((3738029221 : Rat) / 68719476736)
def q11EdgeS001G003082P06AtanIndex : Nat := 0
theorem q11EdgeS001G003082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G003082P06AtanArgument = q11EdgeS001G003082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G003082P06AtanArgument = N3.frac (439099590716780778561) (23885034912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (0 : Int) * 23885034912500000000 ≤ (439099590716780778561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439099590716780778561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G003082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G003082P06AtanMagnitude = N3.frac (439099590716780778561) (23885034912500000000) := rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (439099590716780778561 : Int) * 23885034912500000000 = (439099590716780778561 : Int) * 23885034912500000000 := rfl
  have hBridge11 : q11EdgeS001G003082P06AtanArgument = q11EdgeS001G003082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G003082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G003082P06AtanMagnitude = q11EdgeS001G003082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G003082P06AtanMagnitude = N3.frac (439099590716780778561) (23885034912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt5 : (1 : Int) * 23885034912500000000 < (439099590716780778561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415214555804280778560 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G003082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (23885034912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (439099590716780778561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (439099590716780778561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 23885034912500000000 * (439099590716780778561 : Int) = (23885034912500000000 : Int) * 1 * (439099590716780778561 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G003082P06AtanMagnitude) = N3.frac (23885034912500000000) (439099590716780778561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G003082P06AtanReduced = N3.frac (23885034912500000000) (439099590716780778561) := rfl
  have hInt14 : (439099590716780778561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (439099590716780778561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (23885034912500000000 : Int) * 439099590716780778561 = (23885034912500000000 : Int) * 439099590716780778561 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G003082P06AtanMagnitude) = q11EdgeS001G003082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G003082P06AtanIndex_exact : atIdx q11EdgeS001G003082P06AtanReduced = q11EdgeS001G003082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G003082P06AtanReduced = N3.frac (23885034912500000000) (439099590716780778561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (439099590716780778561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439099590716780778560 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (23885034912500000000 : Int) * 8 < (1 : Int) * 439099590716780778561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248019311416780778560 rfl
  have hBridge13 : q11EdgeS001G003082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G003082P06AtanIndex]
theorem q11EdgeS001G003082P06AtanRatio_exact : (q11EdgeS001G003082P06AtanReduced - (q11EdgeS001G003082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G003082P06AtanReduced * ((q11EdgeS001G003082P06AtanIndex : Rat) / 4)) = q11EdgeS001G003082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G003082P06AtanReduced = N3.frac (23885034912500000000) (439099590716780778561) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G003082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G003082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G003082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G003082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (439099590716780778561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (439099590716780778561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((23885034912500000000 : Int) * 1 - (0 : Int) * 439099590716780778561) * (439099590716780778561 : Int) = (23885034912500000000 : Int) * 439099590716780778561 * 1 := rfl
  have hBridge16 : (q11EdgeS001G003082P06AtanReduced - ((q11EdgeS001G003082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (23885034912500000000) (439099590716780778561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (439099590716780778561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23885034912500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 439099590716780778561 * 1 := rfl
  have hBridge22 : (q11EdgeS001G003082P06AtanReduced * ((q11EdgeS001G003082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G003082P06AtanReduced * ((q11EdgeS001G003082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (439099590716780778561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (439099590716780778561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (23885034912500000000 : Int) * 1 * (439099590716780778561 : Int) = (23885034912500000000 : Int) * 439099590716780778561 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P06AtanReduced - ((q11EdgeS001G003082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P06AtanReduced * ((q11EdgeS001G003082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (23885034912500000000) (439099590716780778561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G003082P06AtanRatio = N3.frac (23885034912500000000) (439099590716780778561) := rfl
  have hInt35 : (439099590716780778561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (439099590716780778561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (23885034912500000000 : Int) * 439099590716780778561 = (23885034912500000000 : Int) * 439099590716780778561 := rfl
  have hBridge38 : ((q11EdgeS001G003082P06AtanReduced - ((q11EdgeS001G003082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G003082P06AtanReduced * ((q11EdgeS001G003082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G003082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G003082P06AtanDown_exact : rdn q11EdgeS001G003082P06AtanRatio = q11EdgeS001G003082P06AtanDown := by
  have hBridge1 : q11EdgeS001G003082P06AtanRatio = N3.frac (23885034912500000000) (439099590716780778561) := rfl
  have hInt2 : 0 < (439099590716780778561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59808467535 : Int) * 439099590716780778561 ≤ (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113094155322407482865 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 < ((59808467535 : Int)+1) * 439099590716780778561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326005435394373295695 rfl
  have hBridge5 : (rdn q11EdgeS001G003082P06AtanRatio) = N3.frac (59808467535) 1099511627776 := root129_rdn_cert (59808467535 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59808467535 : Int) * 1099511627776 = (59808467535 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G003082P06AtanRatio) = q11EdgeS001G003082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G003082P06AtanUp_exact : rup q11EdgeS001G003082P06AtanRatio = q11EdgeS001G003082P06AtanUp := by
  have hBridge1 : q11EdgeS001G003082P06AtanRatio = N3.frac (23885034912500000000) (439099590716780778561) := rfl
  have hInt2 : 0 < (439099590716780778561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59808467536 : Int)-1) * 439099590716780778561 < (23885034912500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113094155322407482864 rfl
  have hInt4 : (23885034912500000000 : Int) * 1099511627776 ≤ (59808467536 : Int) * 439099590716780778561 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326005435394373295696 rfl
  have hBridge5 : (rup q11EdgeS001G003082P06AtanRatio) = N3.frac (59808467536) 1099511627776 := root129_rup_cert (59808467536 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G003082P06AtanUp = N3.frac (3738029221) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59808467536 : Int) * 68719476736 = (3738029221 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G003082P06AtanRatio) = q11EdgeS001G003082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G003082P06AtanH0 : Rat := ((198637480879904822801825265913999794609649744949666760560522862270143180118765800791566956418322795074237606925765933289177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS001G003082P06AtanH1 : Rat := ((164179628599904345294589186064291491561862755424449368818153327827356757831400487289903522737956757 : Rat) / (231 * 2 ^ 320))
def q11EdgeS001G003082P06AtanH2 : Rat := ((135760351329407595830715316826370673568842547340213531801267019437162442877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G003082P06AtanH3 : Rat := ((16039610006281535776879840375110653592588784810311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G003082P06AtanH4 : Rat := ((13265990540660954580981911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G003082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G003082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G003082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G003082P06AtanP1 : Rat := ((3577052788885148976225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G003082P06AtanP2 : Rat := ((12795306654471022171185452640712165615250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G003082P06AtanP3 : Rat := ((45769487353016275108338691727255494419089579624234237965541390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G003082P06AtanP4 : Rat := ((163719872381950421958523360369160745843058899030678415780651835199345301239581562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G003082P06AtanP5 : Rat := ((585634626099776435171083474736928866981582617471339733698984488152583501663612997673787339152522170400390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G003082P06AtanP6 : Rat := ((2094845972557916753339553176581523590581559484287590364308142179677772036039044439568431145260187156631750219701833260058837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G003082P06AtanH6_exact : hsum (-q11EdgeS001G003082P06AtanDown ^ 2) 6 0 = q11EdgeS001G003082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59808467535 : Int) * (59808467535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06AtanDown ^ 2) = (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) := pow_two q11EdgeS001G003082P06AtanDown
  have hBridge8 : (q11EdgeS001G003082P06AtanDown ^ 2) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P06AtanDown ^ 2)) = N3.frac (-3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G003082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G003082P06AtanH5_exact : hsum (-q11EdgeS001G003082P06AtanDown ^ 2) 5 1 = q11EdgeS001G003082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59808467535 : Int) * (59808467535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06AtanDown ^ 2) = (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) := pow_two q11EdgeS001G003082P06AtanDown
  have hBridge8 : (q11EdgeS001G003082P06AtanDown ^ 2) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P06AtanDown ^ 2)) = N3.frac (-3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3577052788885148976225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH6)) = q11EdgeS001G003082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P06AtanDown ^ 2) 5 0 q11EdgeS001G003082P06AtanH6 q11EdgeS001G003082P06AtanH5 q11EdgeS001G003082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f241eb29afb3fedb : q11EdgeS001G003082P06AtanH4 = N3.frac (13265990540660954580981911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanH4_exact : hsum (-q11EdgeS001G003082P06AtanDown ^ 2) 4 2 = q11EdgeS001G003082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59808467535 : Int) * (59808467535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06AtanDown ^ 2) = (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) := pow_two q11EdgeS001G003082P06AtanDown
  have hBridge8 : (q11EdgeS001G003082P06AtanDown ^ 2) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P06AtanDown ^ 2)) = N3.frac (-3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P06AtanH4 = N3.frac (13265990540660954580981911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f241eb29afb3fedb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3577052788885148976225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3577052788885148976225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH5) = N3.frac (-3577052788885148976225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3577052788885148976225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13265990540660954580981911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH5)) = N3.frac (13265990540660954580981911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13265990540660954580981911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13265990540660954580981911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH5)) = q11EdgeS001G003082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P06AtanDown ^ 2) 4 1 q11EdgeS001G003082P06AtanH5 q11EdgeS001G003082P06AtanH4 q11EdgeS001G003082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dd9d9ce4daff6cad : q11EdgeS001G003082P06AtanH3 = N3.frac (16039610006281535776879840375110653592588784810311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanH3_exact : hsum (-q11EdgeS001G003082P06AtanDown ^ 2) 3 3 = q11EdgeS001G003082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59808467535 : Int) * (59808467535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06AtanDown ^ 2) = (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) := pow_two q11EdgeS001G003082P06AtanDown
  have hBridge8 : (q11EdgeS001G003082P06AtanDown ^ 2) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P06AtanDown ^ 2)) = N3.frac (-3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P06AtanH3 = N3.frac (16039610006281535776879840375110653592588784810311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd9d9ce4daff6cad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P06AtanH4 = N3.frac (13265990540660954580981911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f241eb29afb3fedb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3577052788885148976225 : Int) * (13265990540660954580981911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5272572051199474765813254966922803375210451775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH4) = N3.frac (-5272572051199474765813254966922803375210451775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5272572051199474765813254966922803375210451775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16039610006281535776879840375110653592588784810311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH4)) = N3.frac (16039610006281535776879840375110653592588784810311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16039610006281535776879840375110653592588784810311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16039610006281535776879840375110653592588784810311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH4)) = q11EdgeS001G003082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P06AtanDown ^ 2) 3 2 q11EdgeS001G003082P06AtanH4 q11EdgeS001G003082P06AtanH3 q11EdgeS001G003082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d7cecb73f7e63de9 : q11EdgeS001G003082P06AtanH2 = N3.frac (135760351329407595830715316826370673568842547340213531801267019437162442877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanH2_exact : hsum (-q11EdgeS001G003082P06AtanDown ^ 2) 2 4 = q11EdgeS001G003082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59808467535 : Int) * (59808467535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06AtanDown ^ 2) = (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) := pow_two q11EdgeS001G003082P06AtanDown
  have hBridge8 : (q11EdgeS001G003082P06AtanDown ^ 2) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P06AtanDown ^ 2)) = N3.frac (-3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P06AtanH2 = N3.frac (135760351329407595830715316826370673568842547340213531801267019437162442877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7cecb73f7e63de9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P06AtanH3 = N3.frac (16039610006281535776879840375110653592588784810311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd9d9ce4daff6cad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3577052788885148976225 : Int) * (16039610006281535776879840375110653592588784810311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-57374531705599509439718146166810429974742543841825594819331612473855975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH3) = N3.frac (-57374531705599509439718146166810429974742543841825594819331612473855975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-57374531705599509439718146166810429974742543841825594819331612473855975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135760351329407595830715316826370673568842547340213531801267019437162442877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH3)) = N3.frac (135760351329407595830715316826370673568842547340213531801267019437162442877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135760351329407595830715316826370673568842547340213531801267019437162442877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135760351329407595830715316826370673568842547340213531801267019437162442877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH3)) = q11EdgeS001G003082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P06AtanDown ^ 2) 2 3 q11EdgeS001G003082P06AtanH3 q11EdgeS001G003082P06AtanH2 q11EdgeS001G003082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b70e794b1ffe70f9 : q11EdgeS001G003082P06AtanH1 = N3.frac (164179628599904345294589186064291491561862755424449368818153327827356757831400487289903522737956757) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanH1_exact : hsum (-q11EdgeS001G003082P06AtanDown ^ 2) 1 5 = q11EdgeS001G003082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59808467535 : Int) * (59808467535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06AtanDown ^ 2) = (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) := pow_two q11EdgeS001G003082P06AtanDown
  have hBridge8 : (q11EdgeS001G003082P06AtanDown ^ 2) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P06AtanDown ^ 2)) = N3.frac (-3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P06AtanH1 = N3.frac (164179628599904345294589186064291491561862755424449368818153327827356757831400487289903522737956757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b70e794b1ffe70f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P06AtanH2 = N3.frac (135760351329407595830715316826370673568842547340213531801267019437162442877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d7cecb73f7e63de9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3577052788885148976225 : Int) * (135760351329407595830715316826370673568842547340213531801267019437162442877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-97124388668577016609161770254673754181830932337631489256291991651387017902945020621519318719865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH2) = N3.frac (-97124388668577016609161770254673754181830932337631489256291991651387017902945020621519318719865) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-97124388668577016609161770254673754181830932337631489256291991651387017902945020621519318719865 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164179628599904345294589186064291491561862755424449368818153327827356757831400487289903522737956757 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH2)) = N3.frac (164179628599904345294589186064291491561862755424449368818153327827356757831400487289903522737956757) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164179628599904345294589186064291491561862755424449368818153327827356757831400487289903522737956757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164179628599904345294589186064291491561862755424449368818153327827356757831400487289903522737956757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH2)) = q11EdgeS001G003082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P06AtanDown ^ 2) 1 4 q11EdgeS001G003082P06AtanH2 q11EdgeS001G003082P06AtanH1 q11EdgeS001G003082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_044e805fcd033ca1 : q11EdgeS001G003082P06AtanH0 = N3.frac (198637480879904822801825265913999794609649744949666760560522862270143180118765800791566956418322795074237606925765933289177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanH0_exact : hsum (-q11EdgeS001G003082P06AtanDown ^ 2) 0 6 = q11EdgeS001G003082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (59808467535 : Int) * (59808467535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G003082P06AtanDown ^ 2) = (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) := pow_two q11EdgeS001G003082P06AtanDown
  have hBridge8 : (q11EdgeS001G003082P06AtanDown ^ 2) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G003082P06AtanDown ^ 2)) = N3.frac (-3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G003082P06AtanH0 = N3.frac (198637480879904822801825265913999794609649744949666760560522862270143180118765800791566956418322795074237606925765933289177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_044e805fcd033ca1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G003082P06AtanH1 = N3.frac (164179628599904345294589186064291491561862755424449368818153327827356757831400487289903522737956757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b70e794b1ffe70f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3577052788885148976225 : Int) * (164179628599904345294589186064291491561862755424449368818153327827356757831400487289903522737956757 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-195759732787138601680510330232119713737601098183449927437908183486686776530971194915735784247817946326937316135623700775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH1) = N3.frac (-195759732787138601680510330232119713737601098183449927437908183486686776530971194915735784247817946326937316135623700775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-195759732787138601680510330232119713737601098183449927437908183486686776530971194915735784247817946326937316135623700775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198637480879904822801825265913999794609649744949666760560522862270143180118765800791566956418322795074237606925765933289177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH1)) = N3.frac (198637480879904822801825265913999794609649744949666760560522862270143180118765800791566956418322795074237606925765933289177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198637480879904822801825265913999794609649744949666760560522862270143180118765800791566956418322795074237606925765933289177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198637480879904822801825265913999794609649744949666760560522862270143180118765800791566956418322795074237606925765933289177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G003082P06AtanDown ^ 2)) * q11EdgeS001G003082P06AtanH1)) = q11EdgeS001G003082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G003082P06AtanDown ^ 2) 0 5 q11EdgeS001G003082P06AtanH1 q11EdgeS001G003082P06AtanH0 q11EdgeS001G003082P06AtanH1_exact hBridge33
theorem q11EdgeS001G003082P06AtanP0_exact : (q11EdgeS001G003082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G003082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G003082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G003082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d624b25a726eee7a : q11EdgeS001G003082P06AtanP1 = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanP1_exact : (q11EdgeS001G003082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G003082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G003082P06AtanP1 = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d624b25a726eee7a
  have hBridge2 : q11EdgeS001G003082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59808467535 : Int) * (59808467535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P06AtanDown ^ 2) = (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) := pow_two q11EdgeS001G003082P06AtanDown
  have hBridge10 : (q11EdgeS001G003082P06AtanDown ^ 2) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3577052788885148976225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P06AtanP0 * (q11EdgeS001G003082P06AtanDown ^ 2)) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3577052788885148976225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3577052788885148976225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P06AtanP0 * (q11EdgeS001G003082P06AtanDown ^ 2)) = q11EdgeS001G003082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P06AtanDown ^ 2) 0 q11EdgeS001G003082P06AtanP0 q11EdgeS001G003082P06AtanP1 q11EdgeS001G003082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_41cf26808e57ad15 : q11EdgeS001G003082P06AtanP2 = N3.frac (12795306654471022171185452640712165615250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanP2_exact : (q11EdgeS001G003082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G003082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G003082P06AtanP2 = N3.frac (12795306654471022171185452640712165615250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41cf26808e57ad15
  have hBridge2 : q11EdgeS001G003082P06AtanP1 = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d624b25a726eee7a
  have hBridge3 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59808467535 : Int) * (59808467535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P06AtanDown ^ 2) = (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) := pow_two q11EdgeS001G003082P06AtanDown
  have hBridge10 : (q11EdgeS001G003082P06AtanDown ^ 2) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3577052788885148976225 : Int) * (3577052788885148976225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12795306654471022171185452640712165615250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P06AtanP1 * (q11EdgeS001G003082P06AtanDown ^ 2)) = N3.frac (12795306654471022171185452640712165615250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12795306654471022171185452640712165615250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12795306654471022171185452640712165615250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P06AtanP1 * (q11EdgeS001G003082P06AtanDown ^ 2)) = q11EdgeS001G003082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P06AtanDown ^ 2) 1 q11EdgeS001G003082P06AtanP1 q11EdgeS001G003082P06AtanP2 q11EdgeS001G003082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_31e3c09487aed991 : q11EdgeS001G003082P06AtanP3 = N3.frac (45769487353016275108338691727255494419089579624234237965541390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanP3_exact : (q11EdgeS001G003082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G003082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G003082P06AtanP3 = N3.frac (45769487353016275108338691727255494419089579624234237965541390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31e3c09487aed991
  have hBridge2 : q11EdgeS001G003082P06AtanP2 = N3.frac (12795306654471022171185452640712165615250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_41cf26808e57ad15
  have hBridge3 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59808467535 : Int) * (59808467535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P06AtanDown ^ 2) = (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) := pow_two q11EdgeS001G003082P06AtanDown
  have hBridge10 : (q11EdgeS001G003082P06AtanDown ^ 2) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12795306654471022171185452640712165615250625 : Int) * (3577052788885148976225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (45769487353016275108338691727255494419089579624234237965541390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P06AtanP2 * (q11EdgeS001G003082P06AtanDown ^ 2)) = N3.frac (45769487353016275108338691727255494419089579624234237965541390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45769487353016275108338691727255494419089579624234237965541390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (45769487353016275108338691727255494419089579624234237965541390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P06AtanP2 * (q11EdgeS001G003082P06AtanDown ^ 2)) = q11EdgeS001G003082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P06AtanDown ^ 2) 2 q11EdgeS001G003082P06AtanP2 q11EdgeS001G003082P06AtanP3 q11EdgeS001G003082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8417712b057394d4 : q11EdgeS001G003082P06AtanP4 = N3.frac (163719872381950421958523360369160745843058899030678415780651835199345301239581562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanP4_exact : (q11EdgeS001G003082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G003082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G003082P06AtanP4 = N3.frac (163719872381950421958523360369160745843058899030678415780651835199345301239581562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8417712b057394d4
  have hBridge2 : q11EdgeS001G003082P06AtanP3 = N3.frac (45769487353016275108338691727255494419089579624234237965541390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31e3c09487aed991
  have hBridge3 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59808467535 : Int) * (59808467535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P06AtanDown ^ 2) = (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) := pow_two q11EdgeS001G003082P06AtanDown
  have hBridge10 : (q11EdgeS001G003082P06AtanDown ^ 2) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45769487353016275108338691727255494419089579624234237965541390625 : Int) * (3577052788885148976225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (163719872381950421958523360369160745843058899030678415780651835199345301239581562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P06AtanP3 * (q11EdgeS001G003082P06AtanDown ^ 2)) = N3.frac (163719872381950421958523360369160745843058899030678415780651835199345301239581562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (163719872381950421958523360369160745843058899030678415780651835199345301239581562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (163719872381950421958523360369160745843058899030678415780651835199345301239581562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P06AtanP3 * (q11EdgeS001G003082P06AtanDown ^ 2)) = q11EdgeS001G003082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P06AtanDown ^ 2) 3 q11EdgeS001G003082P06AtanP3 q11EdgeS001G003082P06AtanP4 q11EdgeS001G003082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e6d3c90b406dcc5f : q11EdgeS001G003082P06AtanP5 = N3.frac (585634626099776435171083474736928866981582617471339733698984488152583501663612997673787339152522170400390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanP5_exact : (q11EdgeS001G003082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G003082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G003082P06AtanP5 = N3.frac (585634626099776435171083474736928866981582617471339733698984488152583501663612997673787339152522170400390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6d3c90b406dcc5f
  have hBridge2 : q11EdgeS001G003082P06AtanP4 = N3.frac (163719872381950421958523360369160745843058899030678415780651835199345301239581562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8417712b057394d4
  have hBridge3 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59808467535 : Int) * (59808467535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P06AtanDown ^ 2) = (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) := pow_two q11EdgeS001G003082P06AtanDown
  have hBridge10 : (q11EdgeS001G003082P06AtanDown ^ 2) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (163719872381950421958523360369160745843058899030678415780651835199345301239581562890625 : Int) * (3577052788885148976225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (585634626099776435171083474736928866981582617471339733698984488152583501663612997673787339152522170400390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P06AtanP4 * (q11EdgeS001G003082P06AtanDown ^ 2)) = N3.frac (585634626099776435171083474736928866981582617471339733698984488152583501663612997673787339152522170400390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (585634626099776435171083474736928866981582617471339733698984488152583501663612997673787339152522170400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (585634626099776435171083474736928866981582617471339733698984488152583501663612997673787339152522170400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P06AtanP4 * (q11EdgeS001G003082P06AtanDown ^ 2)) = q11EdgeS001G003082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P06AtanDown ^ 2) 4 q11EdgeS001G003082P06AtanP4 q11EdgeS001G003082P06AtanP5 q11EdgeS001G003082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_dedbb47a280667a9 : q11EdgeS001G003082P06AtanP6 = N3.frac (2094845972557916753339553176581523590581559484287590364308142179677772036039044439568431145260187156631750219701833260058837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanP6_exact : (q11EdgeS001G003082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G003082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G003082P06AtanP6 = N3.frac (2094845972557916753339553176581523590581559484287590364308142179677772036039044439568431145260187156631750219701833260058837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dedbb47a280667a9
  have hBridge2 : q11EdgeS001G003082P06AtanP5 = N3.frac (585634626099776435171083474736928866981582617471339733698984488152583501663612997673787339152522170400390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e6d3c90b406dcc5f
  have hBridge3 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (59808467535 : Int) * (59808467535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3577052788885148976225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G003082P06AtanDown ^ 2) = (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanDown) := pow_two q11EdgeS001G003082P06AtanDown
  have hBridge10 : (q11EdgeS001G003082P06AtanDown ^ 2) = N3.frac (3577052788885148976225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (585634626099776435171083474736928866981582617471339733698984488152583501663612997673787339152522170400390625 : Int) * (3577052788885148976225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2094845972557916753339553176581523590581559484287590364308142179677772036039044439568431145260187156631750219701833260058837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G003082P06AtanP5 * (q11EdgeS001G003082P06AtanDown ^ 2)) = N3.frac (2094845972557916753339553176581523590581559484287590364308142179677772036039044439568431145260187156631750219701833260058837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2094845972557916753339553176581523590581559484287590364308142179677772036039044439568431145260187156631750219701833260058837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2094845972557916753339553176581523590581559484287590364308142179677772036039044439568431145260187156631750219701833260058837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G003082P06AtanP5 * (q11EdgeS001G003082P06AtanDown ^ 2)) = q11EdgeS001G003082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G003082P06AtanDown ^ 2) 5 q11EdgeS001G003082P06AtanP5 q11EdgeS001G003082P06AtanP6 q11EdgeS001G003082P06AtanP5_exact hBridge19
def q11EdgeS001G003082P06AtanSeries : QI := ⟨((186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285 : Rat) / (1001 * 2 ^ 520)), ((186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G003082P06AtanShifted : QI := ⟨((186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285 : Rat) / (1001 * 2 ^ 520)), ((186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS001G003082P06AtanPositive : QI := ⟨((496891152836423370749756057299615488622080543373568752517749927705360391795325000859712015644897297150971375552001741019514448181853879477590253391481197596025452999391656173 : Rat) / (95462799072265625 * 2 ^ 520)), ((496891152836721383446082568188064418145293032610496798675551990174481851527128481245319153925983944333209375424124436020994372259819821770716785347641997071797067694539982611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G003082P06AtanValue : QI := ⟨((104209952663 : Rat) / 68719476736), ((833679621305 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a1212e9be15281a7 : q11EdgeS001G003082P06AtanSeries.lo = N3.frac (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0c8d48710ecfc8b : q11EdgeS001G003082P06AtanSeries.hi = N3.frac (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanSeries_exact : atser q11EdgeS001G003082P06AtanRatio = q11EdgeS001G003082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G003082P06AtanRatio q11EdgeS001G003082P06AtanDown q11EdgeS001G003082P06AtanUp q11EdgeS001G003082P06AtanH0 q11EdgeS001G003082P06AtanP6 q11EdgeS001G003082P06AtanSeries
    q11EdgeS001G003082P06AtanDown_exact q11EdgeS001G003082P06AtanUp_exact q11EdgeS001G003082P06AtanH0_exact q11EdgeS001G003082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P06AtanDown = N3.frac (59808467535) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G003082P06AtanUp = N3.frac (3738029221) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G003082P06AtanH0 = N3.frac (198637480879904822801825265913999794609649744949666760560522862270143180118765800791566956418322795074237606925765933289177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_044e805fcd033ca1
  have hBridge7 : q11EdgeS001G003082P06AtanP6 = N3.frac (2094845972557916753339553176581523590581559484287590364308142179677772036039044439568431145260187156631750219701833260058837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_dedbb47a280667a9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (59808467535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59808467535 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G003082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (59808467535 : Int) * (198637480879904822801825265913999794609649744949666760560522862270143180118765800791566956418322795074237606925765933289177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (11880203326439970828432894155160198817907904768543174658052650010709134787934861840910709614724018768347997828695762976134718371368695 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanH0) = N3.frac (11880203326439970828432894155160198817907904768543174658052650010709134787934861840910709614724018768347997828695762976134718371368695) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (59808467535 : Int) * (2094845972557916753339553176581523590581559484287590364308142179677772036039044439568431145260187156631750219701833260058837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (125289527340555665049341268992982175948133832185685690907102344289422165578572039356350783562176772685433992965266211914212218171273193359375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanP6) = N3.frac (125289527340555665049341268992982175948133832185685690907102344289422165578572039356350783562176772685433992965266211914212218171273193359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (125289527340555665049341268992982175948133832185685690907102344289422165578572039356350783562176772685433992965266211914212218171273193359375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (125289527340555665049341268992982175948133832185685690907102344289422165578572039356350783562176772685433992965266211914212218171273193359375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanP6) / (13 : Rat)) = N3.frac (125289527340555665049341268992982175948133832185685690907102344289422165578572039356350783562176772685433992965266211914212218171273193359375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((11880203326439970828432894155160198817907904768543174658052650010709134787934861840910709614724018768347997828695762976134718371368695 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (125289527340555665049341268992982175948133832185685690907102344289422165578572039356350783562176772685433992965266211914212218171273193359375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanH0) - ((q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanP6) / (13 : Rat))) = N3.frac (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((11880203326439970828432894155160198817907904768543174658052650010709134787934861840910709614724018768347997828695762976134718371368695 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (125289527340555665049341268992982175948133832185685690907102344289422165578572039356350783562176772685433992965266211914212218171273193359375 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (186709699066863523148912850149168260170940193665665331383946268825133803137529637449312347271256197566506864628161194290119320654215308343985866981094552956035 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanH0) + ((q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanP6) / (13 : Rat))) = N3.frac (186709699066863523148912850149168260170940193665665331383946268825133803137529637449312347271256197566506864628161194290119320654215308343985866981094552956035) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3738029221 : Int) * 1099511627776 - (59808467535 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G003082P06AtanUp - q11EdgeS001G003082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((186709699066863523148912850149168260170940193665665331383946268825133803137529637449312347271256197566506864628161194290119320654215308343985866981094552956035 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanH0) + ((q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P06AtanUp - q11EdgeS001G003082P06AtanDown)) = N3.frac (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G003082P06AtanSeries.lo = N3.frac (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1212e9be15281a7
  have hBridge52 : q11EdgeS001G003082P06AtanSeries.hi = N3.frac (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0c8d48710ecfc8b
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanH0) - ((q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanP6) / (13 : Rat))) = q11EdgeS001G003082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanH0) + ((q11EdgeS001G003082P06AtanDown * q11EdgeS001G003082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G003082P06AtanUp - q11EdgeS001G003082P06AtanDown)) = q11EdgeS001G003082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0d5dd8c423dddc84 : q11EdgeS001G003082P06AtanShifted.lo = N3.frac (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb85dcd09922bd36 : q11EdgeS001G003082P06AtanShifted.hi = N3.frac (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanShifted_exact : atanS q11EdgeS001G003082P06AtanReduced = q11EdgeS001G003082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G003082P06AtanReduced q11EdgeS001G003082P06AtanRatio q11EdgeS001G003082P06AtanIndex q11EdgeS001G003082P06AtanSeries q11EdgeS001G003082P06AtanShifted
    q11EdgeS001G003082P06AtanIndex_exact q11EdgeS001G003082P06AtanRatio_exact q11EdgeS001G003082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P06AtanSeries.lo = N3.frac (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1212e9be15281a7
  have hBridge5 : q11EdgeS001G003082P06AtanSeries.hi = N3.frac (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0c8d48710ecfc8b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G003082P06AtanSeries.lo) = N3.frac (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G003082P06AtanSeries.hi) = N3.frac (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G003082P06AtanShifted.lo = N3.frac (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d5dd8c423dddc84
  have hBridge17 : q11EdgeS001G003082P06AtanShifted.hi = N3.frac (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb85dcd09922bd36
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G003082P06AtanSeries.lo) = q11EdgeS001G003082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G003082P06AtanSeries.hi) = q11EdgeS001G003082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G003082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3647656d86e3e19b : q11EdgeS001G003082P06AtanPositive.lo = N3.frac (496891152836423370749756057299615488622080543373568752517749927705360391795325000859712015644897297150971375552001741019514448181853879477590253391481197596025452999391656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc04a74f8a1994fd : q11EdgeS001G003082P06AtanPositive.hi = N3.frac (496891152836721383446082568188064418145293032610496798675551990174481851527128481245319153925983944333209375424124436020994372259819821770716785347641997071797067694539982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G003082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G003082P06AtanPositive_exact : atanP q11EdgeS001G003082P06AtanMagnitude = q11EdgeS001G003082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G003082P06AtanMagnitude q11EdgeS001G003082P06AtanReduced q11EdgeS001G003082P06AtanShifted q11EdgeS001G003082P06AtanPositive
    q11EdgeS001G003082P06AtanReduced_exact q11EdgeS001G003082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P06AtanMagnitude = N3.frac (439099590716780778561) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (1 : Int) * 23885034912500000000 < (439099590716780778561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415214555804280778560 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G003082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G003082P06AtanShifted.lo = N3.frac (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d5dd8c423dddc84
  have hBridge24 : q11EdgeS001G003082P06AtanShifted.hi = N3.frac (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb85dcd09922bd36
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (186709699069988393447779158372781238997963153137719678124753904947143819254114634559870932656996623975673420091292181048171848683733651767640834554686149422211 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496891152836423370749756057299615488622080543373568752517749927705360391795325000859712015644897297150971375552001741019514448181853879477590253391481197596025452999391656173 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P06AtanShifted.hi) = N3.frac (496891152836423370749756057299615488622080543373568752517749927705360391795325000859712015644897297150971375552001741019514448181853879477590253391481197596025452999391656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (186709699066863503854325639703595842572384768746410235371336112229537403443768616878298848171162136688486196052938200733284404003218673555304268605022775612285 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (496891152836721383446082568188064418145293032610496798675551990174481851527128481245319153925983944333209375424124436020994372259819821770716785347641997071797067694539982611 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P06AtanShifted.lo) = N3.frac (496891152836721383446082568188064418145293032610496798675551990174481851527128481245319153925983944333209375424124436020994372259819821770716785347641997071797067694539982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G003082P06AtanPositive.lo = N3.frac (496891152836423370749756057299615488622080543373568752517749927705360391795325000859712015644897297150971375552001741019514448181853879477590253391481197596025452999391656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3647656d86e3e19b
  have hBridge46 : q11EdgeS001G003082P06AtanPositive.hi = N3.frac (496891152836721383446082568188064418145293032610496798675551990174481851527128481245319153925983944333209375424124436020994372259819821770716785347641997071797067694539982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc04a74f8a1994fd
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (496891152836423370749756057299615488622080543373568752517749927705360391795325000859712015644897297150971375552001741019514448181853879477590253391481197596025452999391656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496891152836423370749756057299615488622080543373568752517749927705360391795325000859712015644897297150971375552001741019514448181853879477590253391481197596025452999391656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G003082P06AtanShifted.hi) = q11EdgeS001G003082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (496891152836721383446082568188064418145293032610496798675551990174481851527128481245319153925983944333209375424124436020994372259819821770716785347641997071797067694539982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (496891152836721383446082568188064418145293032610496798675551990174481851527128481245319153925983944333209375424124436020994372259819821770716785347641997071797067694539982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G003082P06AtanShifted.lo) = q11EdgeS001G003082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G003082P06AtanValue_exact : atanI q11EdgeS001G003082P06AtanArgument = q11EdgeS001G003082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G003082P06AtanArgument q11EdgeS001G003082P06AtanMagnitude q11EdgeS001G003082P06AtanPositive q11EdgeS001G003082P06AtanValue
    q11EdgeS001G003082P06AtanMagnitude_exact q11EdgeS001G003082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P06AtanArgument = N3.frac (439099590716780778561) (23885034912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (23885034912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23885034912499999999 rfl
  have hInt7 : (0 : Int) * 23885034912500000000 ≤ (439099590716780778561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439099590716780778561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G003082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G003082P06AtanPositive.lo = N3.frac (496891152836423370749756057299615488622080543373568752517749927705360391795325000859712015644897297150971375552001741019514448181853879477590253391481197596025452999391656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3647656d86e3e19b
  have hBridge10 : q11EdgeS001G003082P06AtanPositive.hi = N3.frac (496891152836721383446082568188064418145293032610496798675551990174481851527128481245319153925983944333209375424124436020994372259819821770716785347641997071797067694539982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc04a74f8a1994fd
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1667359242608 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (496891152836423370749756057299615488622080543373568752517749927705360391795325000859712015644897297150971375552001741019514448181853879477590253391481197596025452999391656173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9693382631101253159397068389970599487611263573162060333771354791289808190592966326144943360611367624879168331507277147325663852939365106134021831849834488901416527748661248 rfl
  have hInt13 : (496891152836423370749756057299615488622080543373568752517749927705360391795325000859712015644897297150971375552001741019514448181853879477590253391481197596025452999391656173 : Int) * 1099511627776 < ((1667359242608 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 317973017219302548028923220262472075649274605235748725093506111155133184829514956617670392881211638505924588749661485960696983527303762738504163779846703111098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G003082P06AtanPositive.lo) = N3.frac (1667359242608) 1099511627776 := root129_rdn_cert (1667359242608 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1667359242610 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (496891152836721383446082568188064418145293032610496798675551990174481851527128481245319153925983944333209375424124436020994372259819821770716785347641997071797067694539982611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9695407616574214512147235649595541978361555516459542740267815213347930091477816865031684559495315534179636719508565988532162277931524713537939427328843967319828135344603135 rfl
  have hInt17 : (496891152836721383446082568188064418145293032610496798675551990174481851527128481245319153925983944333209375424124436020994372259819821770716785347641997071797067694539982611 : Int) * 1099511627776 ≤ (1667359242610 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 317970992233829586676173053002847133158524313292451242687009650733075062928630106078783651682327690596624120361660197119490485102311603131100246184367693632680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G003082P06AtanPositive.hi) = N3.frac (1667359242610) 1099511627776 := root129_rup_cert (1667359242610 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G003082P06AtanValue.lo = N3.frac (104209952663) (68719476736) := rfl
  have hBridge20 : q11EdgeS001G003082P06AtanValue.hi = N3.frac (833679621305) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1667359242608 : Int) * 68719476736 = (104209952663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G003082P06AtanPositive.lo) = q11EdgeS001G003082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1667359242610 : Int) * 549755813888 = (833679621305 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G003082P06AtanPositive.hi) = q11EdgeS001G003082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G003082P06 : EV := ⟨⟨((-445240587753 : Rat) / 549755813888), ((-890481175503 : Rat) / 1099511627776)⟩, ⟨((187183969835 : Rat) / 549755813888), ((374367939671 : Rat) / 1099511627776)⟩, ⟨((104209952663 : Rat) / 68719476736), ((833679621305 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G003082P06AtU_exact : edge q11EdgeS001G003082P06U q11EdgeS001G003082Y = q11EdgeS001G003082P06 := by
  refine q11Edge082_exact q11EdgeS001G003082P06U q11EdgeS001G003082Y q11EdgeS001G003082P06LogArgument q11EdgeS001G003082P06AtanArgument q11EdgeS001G003082P06LogValue q11EdgeS001G003082P06AtanValue q11EdgeS001G003082P06
    q11EdgeS001G003082P06LogArgument_exact q11EdgeS001G003082P06AtanArgument_exact q11EdgeS001G003082P06LogValue_exact q11EdgeS001G003082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G003082P06U = N3.frac (439099590716780778561) (312848121442548445000) := rfl
  have hBridge5 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := rfl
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
  have hInt17 : 0 < (312848121442548445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312848121442548444999 rfl
  have hInt18 : (0 : Int) * 312848121442548445000 ≤ (439099590716780778561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439099590716780778561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G003082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62569624288509689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62569624288509688 rfl
  have hInt22 : (0 : Int) * 62569624288509689 ≤ (4777006982500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4777006982500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G003082P06LogValue.lo = N3.frac (187183969835) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G003082P06LogValue.hi = N3.frac (374367939671) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (187183969835 : Int) * (549755813888 : Int) = (187183969835 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.lo) = N3.frac (187183969835) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (374367939671 : Int) * (1099511627776 : Int) = (374367939671 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.hi) = N3.frac (374367939671) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G003082P06AtanValue.lo = N3.frac (104209952663) (68719476736) := rfl
  have hBridge37 : q11EdgeS001G003082P06AtanValue.hi = N3.frac (833679621305) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((187183969835 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-362571844053 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.lo) - (1 : Rat)) = N3.frac (-362571844053) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171990073626980085013843804160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (439099590716780778561 : Int) * (-362571844053 : Int) * (171990073626980085013843804160000 : Int) = (-159205148329100766934606817747733 : Int) * 312848121442548445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.lo) - (1 : Rat))) = N3.frac (-159205148329100766934606817747733) (171990073626980085013843804160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (134367245021078191417065472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4777006982500000 : Int) * (104209952663 : Int) * (134367245021078191417065472 : Int) = (15556614734910795918671875 : Int) * 62569624288509689 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS001G003082Y * q11EdgeS001G003082P06AtanValue.lo) = N3.frac (15556614734910795918671875) (134367245021078191417065472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171990073626980085013843804160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (134367245021078191417065472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171990073626980085013843804160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-159205148329100766934606817747733 : Int) * 134367245021078191417065472 + (15556614734910795918671875 : Int) * 171990073626980085013843804160000) * (171990073626980085013843804160000 : Int) = (-139292681468414948158706817747733 : Int) * 171990073626980085013843804160000 * 134367245021078191417065472 := rfl
  have hBridge57 : ((q11EdgeS001G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P06AtanValue.lo)) = N3.frac (-139292681468414948158706817747733) (171990073626980085013843804160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((374367939671 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-725143688105 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.hi) - (1 : Rat)) = N3.frac (-725143688105) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312848121442548445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4046825261811296117972795392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (439099590716780778561 : Int) * (-725143688105 : Int) * (4046825261811296117972795392000 : Int) = (-3746003490091322756217610055493 : Int) * 312848121442548445000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.hi) - (1 : Rat))) = N3.frac (-3746003490091322756217610055493) (4046825261811296117972795392000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62569624288509689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1074937960168625531336523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4777006982500000 : Int) * (833679621305 : Int) * (1074937960168625531336523776 : Int) = (124452917879435648817578125 : Int) * 62569624288509689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G003082Y * q11EdgeS001G003082P06AtanValue.hi) = N3.frac (124452917879435648817578125) (1074937960168625531336523776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4046825261811296117972795392000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1074937960168625531336523776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68796029450792034005537521664000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3746003490091322756217610055493 : Int) * 1074937960168625531336523776 + (124452917879435648817578125 : Int) * 4046825261811296117972795392000) * (68796029450792034005537521664000 : Int) = (-55717072587268605331374370943381 : Int) * 4046825261811296117972795392000 * 1074937960168625531336523776 := rfl
  have hBridge77 : ((q11EdgeS001G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P06AtanValue.hi)) = N3.frac (-55717072587268605331374370943381) (68796029450792034005537521664000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171990073626980085013843804160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-890481175506 : Int) * 171990073626980085013843804160000 ≤ (-139292681468414948158706817747733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95925479389057842912775941128192 rfl
  have hInt80 : (-139292681468414948158706817747733 : Int) * 1099511627776 < ((-890481175506 : Int)+1) * 171990073626980085013843804160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76064594237922242101067863031807 rfl
  have hBridge81 : (rdn ((q11EdgeS001G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P06AtanValue.lo))) = N3.frac (-890481175506) 1099511627776 := root129_rdn_cert (-890481175506 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68796029450792034005537521664000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-890481175503 : Int)-1) * 68796029450792034005537521664000 < (-55717072587268605331374370943381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7841903449447457532706075705343 rfl
  have hInt84 : (-55717072587268605331374370943381 : Int) * 1099511627776 ≤ (-890481175503 : Int) * 68796029450792034005537521664000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60954126001344576472831445958656 rfl
  have hBridge85 : (rup ((q11EdgeS001G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P06AtanValue.hi))) = N3.frac (-890481175503) 1099511627776 := root129_rup_cert (-890481175503 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G003082P06.g.lo = N3.frac (-445240587753) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-890481175506 : Int) * 549755813888 = (-445240587753 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P06AtanValue.lo))) = q11EdgeS001G003082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G003082P06.g.hi = N3.frac (-890481175503) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-890481175503 : Int) * 1099511627776 = (-890481175503 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G003082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G003082Y * q11EdgeS001G003082P06AtanValue.hi))) = q11EdgeS001G003082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G003082P06.l.lo = N3.frac (187183969835) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (187183969835 : Int) * 549755813888 = (187183969835 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.lo) = q11EdgeS001G003082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G003082P06.l.hi = N3.frac (374367939671) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (374367939671 : Int) * 1099511627776 = (374367939671 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G003082P06LogValue.hi) = q11EdgeS001G003082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G003082P06.a.lo = N3.frac (104209952663) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104209952663 : Int) * 68719476736 = (104209952663 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS001G003082P06AtanValue.lo = q11EdgeS001G003082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G003082P06.a.hi = N3.frac (833679621305) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (833679621305 : Int) * 549755813888 = (833679621305 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G003082P06AtanValue.hi = q11EdgeS001G003082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G003082P06_exact : edge (q11EdgeS001G003082X - pinnedEdge 6) q11EdgeS001G003082Y = q11EdgeS001G003082P06 := by
  rw [q11EdgeS001G003082P06U_exact]
  exact q11EdgeS001G003082P06AtU_exact

end Li2Lean.P0.Q11Data
end
