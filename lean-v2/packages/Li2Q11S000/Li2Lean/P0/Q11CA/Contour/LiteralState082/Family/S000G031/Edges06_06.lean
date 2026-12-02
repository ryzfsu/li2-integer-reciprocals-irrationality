/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G031.Coordinates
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
def q11EdgeS000G031082P06U : Rat := ((7028641747581495164049 : Rat) / 5002919711718401005000)
def q11EdgeS000G031082P06LogArgument : Rat := ((49478361116957787932367466533018373422074401 : Rat) / 25029205641900528618149519113985010025000000)
def q11EdgeS000G031082P06AtanArgument : Rat := ((7028641747581495164049 : Rat) / 276688093550000000000)
theorem q11EdgeS000G031082P06U_exact : q11EdgeS000G031082X - pinnedEdge 6 = q11EdgeS000G031082P06U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031561459299896169049 : Int) * 32 - (32 : Int) * 5002919711718401005000) * (5002919711718401005000 : Int) = (7028641747581495164049 : Int) * 5002919711718401005000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G031082X - pinnedEdge 6) = N3.frac (7028641747581495164049) (5002919711718401005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G031082P06U = N3.frac (7028641747581495164049) (5002919711718401005000) := rfl
  have hInt9 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7028641747581495164049 : Int) * 5002919711718401005000 = (7028641747581495164049 : Int) * 5002919711718401005000 := rfl
  have hBridge12 : (q11EdgeS000G031082X - pinnedEdge 6) = q11EdgeS000G031082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G031082P06LogArgument_exact : q11EdgeS000G031082P06U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082P06LogArgument := by
  have hBridge1 : q11EdgeS000G031082P06U = N3.frac (7028641747581495164049) (5002919711718401005000) := rfl
  have hInt2 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7028641747581495164049 : Int) * (7028641747581495164049 : Int) * (25029205641900528618149519113985010025000000 : Int) = (49401804815845454380764966533018373422074401 : Int) * 5002919711718401005000 * 5002919711718401005000 := rfl
  have hBridge6 : (q11EdgeS000G031082P06U * q11EdgeS000G031082P06U) = N3.frac (49401804815845454380764966533018373422074401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06U ^ 2) = (q11EdgeS000G031082P06U * q11EdgeS000G031082P06U) := pow_two q11EdgeS000G031082P06U
  have hBridge8 : (q11EdgeS000G031082P06U ^ 2) = N3.frac (49401804815845454380764966533018373422074401) (25029205641900528618149519113985010025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt10 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55337618710000000 : Int) * (55337618710000000 : Int) * (1001168225676021144725980764559400401 : Int) = (3062252044493342064100000000000000 : Int) * 1000583942343680201 * 1000583942343680201 := rfl
  have hBridge14 : (q11EdgeS000G031082Y * q11EdgeS000G031082Y) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G031082Y ^ 2) = (q11EdgeS000G031082Y * q11EdgeS000G031082Y) := pow_two q11EdgeS000G031082Y
  have hBridge16 : (q11EdgeS000G031082Y ^ 2) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := hBridge15.trans hBridge14
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49401804815845454380764966533018373422074401 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 25029205641900528618149519113985010025000000) * (25029205641900528618149519113985010025000000 : Int) = (49478361116957787932367466533018373422074401 : Int) * 25029205641900528618149519113985010025000000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082P06U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (49478361116957787932367466533018373422074401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082P06LogArgument = N3.frac (49478361116957787932367466533018373422074401) (25029205641900528618149519113985010025000000) := rfl
  have hInt23 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49478361116957787932367466533018373422074401 : Int) * 25029205641900528618149519113985010025000000 = (49478361116957787932367466533018373422074401 : Int) * 25029205641900528618149519113985010025000000 := rfl
  have hBridge26 : ((q11EdgeS000G031082P06U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082P06AtanArgument_exact : q11EdgeS000G031082P06U / q11EdgeS000G031082Y = q11EdgeS000G031082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G031082P06U = N3.frac (7028641747581495164049) (5002919711718401005000) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7028641747581495164049 : Int) * 1000583942343680201 * (276688093550000000000 : Int) = (7028641747581495164049 : Int) * 5002919711718401005000 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082P06U / q11EdgeS000G031082Y) = N3.frac (7028641747581495164049) (276688093550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082P06AtanArgument = N3.frac (7028641747581495164049) (276688093550000000000) := rfl
  have hInt10 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7028641747581495164049 : Int) * 276688093550000000000 = (7028641747581495164049 : Int) * 276688093550000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082P06U / q11EdgeS000G031082Y) = q11EdgeS000G031082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082P06LogK : Int := 1
def q11EdgeS000G031082P06LogDown : Rat := ((1086771073555 : Rat) / 1099511627776)
def q11EdgeS000G031082P06LogUp : Rat := ((271692768389 : Rat) / 274877906944)
def q11EdgeS000G031082P06LogY : Rat := ((-12740554221 : Rat) / 2186282701331)
theorem q11EdgeS000G031082P06LogK_exact : logRed q11EdgeS000G031082P06LogArgument = q11EdgeS000G031082P06LogK := by
  have hBridge1 : q11EdgeS000G031082P06LogArgument = N3.frac (49478361116957787932367466533018373422074401) (25029205641900528618149519113985010025000000) := rfl
  have hInt2 : (25029205641900528618149519113985010025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8164400992009309067226041934667480445714399 : Int) * 49478361116957787932367466533018373422074401 + (16139592537049099561638524915709056958398199 : Int) * 25029205641900528618149519113985010025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082P06LogArgument.num = (49478361116957787932367466533018373422074401 : Int) ∧ q11EdgeS000G031082P06LogArgument.den = (25029205641900528618149519113985010025000000 : Nat) := N3.canonical hInt2 (-8164400992009309067226041934667480445714399) (16139592537049099561638524915709056958398199) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49478361116957787932367466533018373422074401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49478361116957787932367466533018373422074401 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49478361116957787932367466533018373422074401 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25029205641900528618149519113985010025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25029205641900528618149519113985010025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25029205641900528618149519113985010025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50058411283801057236299038227970020050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49478361116957787932367466533018373422074401 : Int) * 1 * (50058411283801057236299038227970020050000000 : Int) = (49478361116957787932367466533018373422074401 : Int) * 25029205641900528618149519113985010025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082P06LogArgument / pow2z (1 : Int)) = N3.frac (49478361116957787932367466533018373422074401) (50058411283801057236299038227970020050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50058411283801057236299038227970020050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50058411283801057236299038227970020049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49478361116957787932367466533018373422074401 : Int) * 3 ≤ (4 : Int) * 50058411283801057236299038227970020050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51798561784330865148093753312824959933776797 rfl
  have hBridge42 : (q11EdgeS000G031082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50058411283801057236299038227970020050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50058411283801057236299038227970020049999999 rfl
  have hInt45 : (2 : Int) * 50058411283801057236299038227970020050000000 ≤ (49478361116957787932367466533018373422074401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48318260783271249324504323143115080166223203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G031082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G031082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49478361116957787932367466533018373422074401 : Int) - (Nat.log2 25029205641900528618149519113985010025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G031082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G031082P06LogDown_exact : rdn (q11EdgeS000G031082P06LogArgument / pow2z q11EdgeS000G031082P06LogK) = q11EdgeS000G031082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G031082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P06LogArgument = N3.frac (49478361116957787932367466533018373422074401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50058411283801057236299038227970020050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49478361116957787932367466533018373422074401 : Int) * 1 * (50058411283801057236299038227970020050000000 : Int) = (49478361116957787932367466533018373422074401 : Int) * 25029205641900528618149519113985010025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P06LogArgument / pow2z q11EdgeS000G031082P06LogK) = N3.frac (49478361116957787932367466533018373422074401) (50058411283801057236299038227970020050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50058411283801057236299038227970020050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086771073555 : Int) * 50058411283801057236299038227970020050000000 ≤ (49478361116957787932367466533018373422074401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40802172860855435079271493727465356340162176 rfl
  have hInt18 : (49478361116957787932367466533018373422074401 : Int) * 1099511627776 < ((1086771073555 : Int)+1) * 50058411283801057236299038227970020050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9256238422945622157027544500504663709837823 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082P06LogArgument / pow2z q11EdgeS000G031082P06LogK)) = N3.frac (1086771073555) 1099511627776 := root129_rdn_cert (1086771073555 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P06LogDown = N3.frac (1086771073555) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086771073555 : Int) * 1099511627776 = (1086771073555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082P06LogArgument / pow2z q11EdgeS000G031082P06LogK)) = q11EdgeS000G031082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P06LogUp_exact : rup (q11EdgeS000G031082P06LogArgument / pow2z q11EdgeS000G031082P06LogK) = q11EdgeS000G031082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G031082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G031082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P06LogArgument = N3.frac (49478361116957787932367466533018373422074401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50058411283801057236299038227970020050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49478361116957787932367466533018373422074401 : Int) * 1 * (50058411283801057236299038227970020050000000 : Int) = (49478361116957787932367466533018373422074401 : Int) * 25029205641900528618149519113985010025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P06LogArgument / pow2z q11EdgeS000G031082P06LogK) = N3.frac (49478361116957787932367466533018373422074401) (50058411283801057236299038227970020050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50058411283801057236299038227970020050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086771073556 : Int)-1) * 50058411283801057236299038227970020050000000 < (49478361116957787932367466533018373422074401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40802172860855435079271493727465356340162175 rfl
  have hInt18 : (49478361116957787932367466533018373422074401 : Int) * 1099511627776 ≤ (1086771073556 : Int) * 50058411283801057236299038227970020050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9256238422945622157027544500504663709837824 rfl
  have hBridge19 : (rup (q11EdgeS000G031082P06LogArgument / pow2z q11EdgeS000G031082P06LogK)) = N3.frac (1086771073556) 1099511627776 := root129_rup_cert (1086771073556 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082P06LogUp = N3.frac (271692768389) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086771073556 : Int) * 274877906944 = (271692768389 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082P06LogArgument / pow2z q11EdgeS000G031082P06LogK)) = q11EdgeS000G031082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082P06LogY_exact : logCoordinate q11EdgeS000G031082P06LogDown = q11EdgeS000G031082P06LogY := by
  have hBridge1 : q11EdgeS000G031082P06LogDown = N3.frac (1086771073555) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086771073555 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12740554221 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082P06LogDown - (1 : Rat)) = N3.frac (-12740554221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086771073555 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186282701331 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082P06LogDown + (1 : Rat)) = N3.frac (2186282701331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12740554221 : Int) * 1099511627776 * (2186282701331 : Int) = (-12740554221 : Int) * 1099511627776 * (2186282701331 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082P06LogDown - (1 : Rat)) / (q11EdgeS000G031082P06LogDown + (1 : Rat))) = N3.frac (-12740554221) (2186282701331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082P06LogDown = ((q11EdgeS000G031082P06LogDown - (1 : Rat)) / (q11EdgeS000G031082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082P06LogDown = N3.frac (-12740554221) (2186282701331) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt23 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12740554221 : Int) * 2186282701331 = (-12740554221 : Int) * 2186282701331 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082P06LogDown = q11EdgeS000G031082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082P06LogH0 : Rat := ((960569583856149033164396057150993965892060788963558864926107109880899558152058488234084675065724035943564287198144190322375532 : Rat) / 960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385)
def q11EdgeS000G031082P06LogH1 : Rat := ((200964860852675826855521985278586326703239921934564778062285157729069060360309777051506026120018865601 : Rat) / 602882298034361818074055526312678627604576186137733190125436771076748668259936904192519368565620176355)
def q11EdgeS000G031082P06LogH2 : Rat := ((8408899673664976742547519085807914077045995316140450770627413049887347056992 : Rat) / 42043478495358965006484423445143087143451362999580984953817772802586596120185)
def q11EdgeS000G031082P06LogH3 : Rat := ((251321376891106035045759539002846864847609967459751 : Rat) / 1759203170920400161985368801060384958298618660607517)
def q11EdgeS000G031082P06LogH4 : Rat := ((52579613447027644209138740 : Rat) / 473203372963778280367984539)
def q11EdgeS000G031082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P06LogP1 : Rat := ((162321721858240916841 : Rat) / 4779832050139174549171561)
def q11EdgeS000G031082P06LogP2 : Rat := ((26348341387024127045075478062080277419281 : Rat) / 22846794427537664441368425987797207250631411176721)
def q11EdgeS000G031082P06LogP3 : Rat := ((4276908142050508039718548589687857896901289710668354811011321 : Rat) / 109203840247685623393466034922449576995977566232677882996929280006718431481)
def q11EdgeS000G031082P06LogP4 : Rat := ((694235093847168499009617048438144731835972592397164347321355827090890417470556961 : Rat) / 521976015614166076254593529275046430826472888430937826948430104828353825333278704928588197892311841)
def q11EdgeS000G031082P06LogP5 : Rat := ((112689435807689865182819405375247551046556202634698431300934133360409543487912930467041931331554680201 : Rat) / 2494957688836537221955919359840094805125970305018561139032583517168113293694715968667799878615157553750942820857137620753801)
def q11EdgeS000G031082P06LogP6 : Rat := ((18291943255537928656619990765393443837491255792425328109606858913963353358772020465876234518514926775015798610630790165041 : Rat) / 11925478724842042436068811882021081161701710539190170687483015964314948634113341288304890986192838036447489924932680641436408602210464681564891853361)
theorem q11EdgeS000G031082P06LogH6_exact : hsum (q11EdgeS000G031082P06LogY ^ 2) 6 0 = q11EdgeS000G031082P06LogH6 := by
  have hBridge1 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt2 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge6 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge8 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082P06LogH5_exact : hsum (q11EdgeS000G031082P06LogY ^ 2) 5 1 = q11EdgeS000G031082P06LogH5 := by
  have hBridge1 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt2 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge6 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge8 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162321721858240916841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4779832050139174549171561 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH6)) = q11EdgeS000G031082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P06LogY ^ 2) 5 0 q11EdgeS000G031082P06LogH6 q11EdgeS000G031082P06LogH5 q11EdgeS000G031082P06LogH6_exact hBridge32
theorem q11EdgeS000G031082P06LogH4_exact : hsum (q11EdgeS000G031082P06LogY ^ 2) 4 2 = q11EdgeS000G031082P06LogH4 := by
  have hBridge1 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt2 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge6 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge8 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P06LogH4 = N3.frac (52579613447027644209138740) (473203372963778280367984539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52578152551530920040887171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162321721858240916841 : Int) * (1 : Int) * (52578152551530920040887171 : Int) = (162321721858240916841 : Int) * 4779832050139174549171561 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH5) = N3.frac (162321721858240916841) (52578152551530920040887171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52578152551530920040887171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473203372963778280367984539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52578152551530920040887171 + (162321721858240916841 : Int) * 9) * (473203372963778280367984539 : Int) = (52579613447027644209138740 : Int) * 9 * 52578152551530920040887171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH5)) = N3.frac (52579613447027644209138740) (473203372963778280367984539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473203372963778280367984539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473203372963778280367984539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52579613447027644209138740 : Int) * 473203372963778280367984539 = (52579613447027644209138740 : Int) * 473203372963778280367984539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH5)) = q11EdgeS000G031082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P06LogY ^ 2) 4 1 q11EdgeS000G031082P06LogH5 q11EdgeS000G031082P06LogH4 q11EdgeS000G031082P06LogH5_exact hBridge32
theorem q11EdgeS000G031082P06LogH3_exact : hsum (q11EdgeS000G031082P06LogY ^ 2) 3 3 = q11EdgeS000G031082P06LogH3 := by
  have hBridge1 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt2 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge6 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge8 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P06LogH3 = N3.frac (251321376891106035045759539002846864847609967459751) (1759203170920400161985368801060384958298618660607517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P06LogH4 = N3.frac (52579613447027644209138740) (473203372963778280367984539) := rfl
  have hInt19 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473203372963778280367984539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251314738702914308855052685865769279756945522943931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162321721858240916841 : Int) * (52579613447027644209138740 : Int) * (251314738702914308855052685865769279756945522943931 : Int) = (948312598818027243836162439655012952063502260 : Int) * 4779832050139174549171561 * 473203372963778280367984539 := rfl
  have hBridge23 : ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH4) = N3.frac (948312598818027243836162439655012952063502260) (251314738702914308855052685865769279756945522943931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251314738702914308855052685865769279756945522943931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1759203170920400161985368801060384958298618660607517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251314738702914308855052685865769279756945522943931 + (948312598818027243836162439655012952063502260 : Int) * 7) * (1759203170920400161985368801060384958298618660607517 : Int) = (251321376891106035045759539002846864847609967459751 : Int) * 7 * 251314738702914308855052685865769279756945522943931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH4)) = N3.frac (251321376891106035045759539002846864847609967459751) (1759203170920400161985368801060384958298618660607517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1759203170920400161985368801060384958298618660607517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1759203170920400161985368801060384958298618660607517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251321376891106035045759539002846864847609967459751 : Int) * 1759203170920400161985368801060384958298618660607517 = (251321376891106035045759539002846864847609967459751 : Int) * 1759203170920400161985368801060384958298618660607517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH4)) = q11EdgeS000G031082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P06LogY ^ 2) 3 2 q11EdgeS000G031082P06LogH4 q11EdgeS000G031082P06LogH3 q11EdgeS000G031082P06LogH4_exact hBridge32
theorem q11EdgeS000G031082P06LogH2_exact : hsum (q11EdgeS000G031082P06LogY ^ 2) 2 4 = q11EdgeS000G031082P06LogH2 := by
  have hBridge1 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt2 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge6 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge8 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P06LogH2 = N3.frac (8408899673664976742547519085807914077045995316140450770627413049887347056992) (42043478495358965006484423445143087143451362999580984953817772802586596120185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P06LogH3 = N3.frac (251321376891106035045759539002846864847609967459751) (1759203170920400161985368801060384958298618660607517) := rfl
  have hInt19 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1759203170920400161985368801060384958298618660607517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8408695699071793001296884689028617428690272599916196990763554560517319224037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162321721858240916841 : Int) * (251321376891106035045759539002846864847609967459751 : Int) * (8408695699071793001296884689028617428690272599916196990763554560517319224037 : Int) = (40794918636748250126879355859329671144543244850755972771697874005566591 : Int) * 4779832050139174549171561 * 1759203170920400161985368801060384958298618660607517 := rfl
  have hBridge23 : ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH3) = N3.frac (40794918636748250126879355859329671144543244850755972771697874005566591) (8408695699071793001296884689028617428690272599916196990763554560517319224037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8408695699071793001296884689028617428690272599916196990763554560517319224037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42043478495358965006484423445143087143451362999580984953817772802586596120185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8408695699071793001296884689028617428690272599916196990763554560517319224037 + (40794918636748250126879355859329671144543244850755972771697874005566591 : Int) * 5) * (42043478495358965006484423445143087143451362999580984953817772802586596120185 : Int) = (8408899673664976742547519085807914077045995316140450770627413049887347056992 : Int) * 5 * 8408695699071793001296884689028617428690272599916196990763554560517319224037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH3)) = N3.frac (8408899673664976742547519085807914077045995316140450770627413049887347056992) (42043478495358965006484423445143087143451362999580984953817772802586596120185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42043478495358965006484423445143087143451362999580984953817772802586596120185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42043478495358965006484423445143087143451362999580984953817772802586596120185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8408899673664976742547519085807914077045995316140450770627413049887347056992 : Int) * 42043478495358965006484423445143087143451362999580984953817772802586596120185 = (8408899673664976742547519085807914077045995316140450770627413049887347056992 : Int) * 42043478495358965006484423445143087143451362999580984953817772802586596120185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH3)) = q11EdgeS000G031082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P06LogY ^ 2) 2 3 q11EdgeS000G031082P06LogH3 q11EdgeS000G031082P06LogH2 q11EdgeS000G031082P06LogH3_exact hBridge32
theorem q11EdgeS000G031082P06LogH1_exact : hsum (q11EdgeS000G031082P06LogY ^ 2) 1 5 = q11EdgeS000G031082P06LogH1 := by
  have hBridge1 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt2 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge6 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge8 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P06LogH1 = N3.frac (200964860852675826855521985278586326703239921934564778062285157729069060360309777051506026120018865601) (602882298034361818074055526312678627604576186137733190125436771076748668259936904192519368565620176355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P06LogH2 = N3.frac (8408899673664976742547519085807914077045995316140450770627413049887347056992) (42043478495358965006484423445143087143451362999580984953817772802586596120185) := rfl
  have hInt19 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42043478495358965006484423445143087143451362999580984953817772802586596120185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200960766011453939358018508770892875868192062045911063375145590358916222753312301397506456188540058785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162321721858240916841 : Int) * (8408899673664976742547519085807914077045995316140450770627413049887347056992 : Int) * (200960766011453939358018508770892875868192062045911063375145590358916222753312301397506456188540058785 : Int) = (1364947073962499167825502564483611682619962884571562379855790050945868999158551333189977159602272 : Int) * 4779832050139174549171561 * 42043478495358965006484423445143087143451362999580984953817772802586596120185 := rfl
  have hBridge23 : ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH2) = N3.frac (1364947073962499167825502564483611682619962884571562379855790050945868999158551333189977159602272) (200960766011453939358018508770892875868192062045911063375145590358916222753312301397506456188540058785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (200960766011453939358018508770892875868192062045911063375145590358916222753312301397506456188540058785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (602882298034361818074055526312678627604576186137733190125436771076748668259936904192519368565620176355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 200960766011453939358018508770892875868192062045911063375145590358916222753312301397506456188540058785 + (1364947073962499167825502564483611682619962884571562379855790050945868999158551333189977159602272 : Int) * 3) * (602882298034361818074055526312678627604576186137733190125436771076748668259936904192519368565620176355 : Int) = (200964860852675826855521985278586326703239921934564778062285157729069060360309777051506026120018865601 : Int) * 3 * 200960766011453939358018508770892875868192062045911063375145590358916222753312301397506456188540058785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH2)) = N3.frac (200964860852675826855521985278586326703239921934564778062285157729069060360309777051506026120018865601) (602882298034361818074055526312678627604576186137733190125436771076748668259936904192519368565620176355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (602882298034361818074055526312678627604576186137733190125436771076748668259936904192519368565620176355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (602882298034361818074055526312678627604576186137733190125436771076748668259936904192519368565620176355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200964860852675826855521985278586326703239921934564778062285157729069060360309777051506026120018865601 : Int) * 602882298034361818074055526312678627604576186137733190125436771076748668259936904192519368565620176355 = (200964860852675826855521985278586326703239921934564778062285157729069060360309777051506026120018865601 : Int) * 602882298034361818074055526312678627604576186137733190125436771076748668259936904192519368565620176355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH2)) = q11EdgeS000G031082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P06LogY ^ 2) 1 4 q11EdgeS000G031082P06LogH2 q11EdgeS000G031082P06LogH1 q11EdgeS000G031082P06LogH2_exact hBridge32
theorem q11EdgeS000G031082P06LogH0_exact : hsum (q11EdgeS000G031082P06LogY ^ 2) 0 6 = q11EdgeS000G031082P06LogH0 := by
  have hBridge1 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt2 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge6 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge8 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082P06LogH0 = N3.frac (960569583856149033164396057150993965892060788963558864926107109880899558152058488234084675065724035943564287198144190322375532) (960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082P06LogH1 = N3.frac (200964860852675826855521985278586326703239921934564778062285157729069060360309777051506026120018865601) (602882298034361818074055526312678627604576186137733190125436771076748668259936904192519368565620176355) := rfl
  have hInt19 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (602882298034361818074055526312678627604576186137733190125436771076748668259936904192519368565620176355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (162321721858240916841 : Int) * (200964860852675826855521985278586326703239921934564778062285157729069060360309777051506026120018865601 : Int) * (960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385 : Int) = (10873654082202711367103612557465918562221531412826398562455771175940079592840296981721798888377749451301168146206332162147 : Int) * 4779832050139174549171561 * 602882298034361818074055526312678627604576186137733190125436771076748668259936904192519368565620176355 := rfl
  have hBridge23 : ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH1) = N3.frac (10873654082202711367103612557465918562221531412826398562455771175940079592840296981721798888377749451301168146206332162147) (960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385 + (10873654082202711367103612557465918562221531412826398562455771175940079592840296981721798888377749451301168146206332162147 : Int) * 1) * (960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385 : Int) = (960569583856149033164396057150993965892060788963558864926107109880899558152058488234084675065724035943564287198144190322375532 : Int) * 1 * 960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH1)) = N3.frac (960569583856149033164396057150993965892060788963558864926107109880899558152058488234084675065724035943564287198144190322375532) (960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (960569583856149033164396057150993965892060788963558864926107109880899558152058488234084675065724035943564287198144190322375532 : Int) * 960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385 = (960569583856149033164396057150993965892060788963558864926107109880899558152058488234084675065724035943564287198144190322375532 : Int) * 960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082P06LogY ^ 2) * q11EdgeS000G031082P06LogH1)) = q11EdgeS000G031082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082P06LogY ^ 2) 0 5 q11EdgeS000G031082P06LogH1 q11EdgeS000G031082P06LogH0 q11EdgeS000G031082P06LogH1_exact hBridge32
theorem q11EdgeS000G031082P06LogP0_exact : (q11EdgeS000G031082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P06LogP0 := by
  have hBridge1 : q11EdgeS000G031082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082P06LogP1_exact : (q11EdgeS000G031082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P06LogP1 := by
  have hBridge1 : q11EdgeS000G031082P06LogP1 = N3.frac (162321721858240916841) (4779832050139174549171561) := rfl
  have hBridge2 : q11EdgeS000G031082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt4 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge8 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge10 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (162321721858240916841 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 1 * 4779832050139174549171561 := rfl
  have hBridge15 : (q11EdgeS000G031082P06LogP0 * (q11EdgeS000G031082P06LogY ^ 2)) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (162321721858240916841 : Int) * 4779832050139174549171561 = (162321721858240916841 : Int) * 4779832050139174549171561 := rfl
  have hBridge19 : (q11EdgeS000G031082P06LogP0 * (q11EdgeS000G031082P06LogY ^ 2)) = q11EdgeS000G031082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P06LogY ^ 2) 0 q11EdgeS000G031082P06LogP0 q11EdgeS000G031082P06LogP1 q11EdgeS000G031082P06LogP0_exact hBridge19
theorem q11EdgeS000G031082P06LogP2_exact : (q11EdgeS000G031082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P06LogP2 := by
  have hBridge1 : q11EdgeS000G031082P06LogP2 = N3.frac (26348341387024127045075478062080277419281) (22846794427537664441368425987797207250631411176721) := rfl
  have hBridge2 : q11EdgeS000G031082P06LogP1 = N3.frac (162321721858240916841) (4779832050139174549171561) := rfl
  have hBridge3 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt4 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge8 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge10 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge9.trans hBridge8
  have hInt11 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22846794427537664441368425987797207250631411176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (162321721858240916841 : Int) * (162321721858240916841 : Int) * (22846794427537664441368425987797207250631411176721 : Int) = (26348341387024127045075478062080277419281 : Int) * 4779832050139174549171561 * 4779832050139174549171561 := rfl
  have hBridge15 : (q11EdgeS000G031082P06LogP1 * (q11EdgeS000G031082P06LogY ^ 2)) = N3.frac (26348341387024127045075478062080277419281) (22846794427537664441368425987797207250631411176721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22846794427537664441368425987797207250631411176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22846794427537664441368425987797207250631411176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26348341387024127045075478062080277419281 : Int) * 22846794427537664441368425987797207250631411176721 = (26348341387024127045075478062080277419281 : Int) * 22846794427537664441368425987797207250631411176721 := rfl
  have hBridge19 : (q11EdgeS000G031082P06LogP1 * (q11EdgeS000G031082P06LogY ^ 2)) = q11EdgeS000G031082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P06LogY ^ 2) 1 q11EdgeS000G031082P06LogP1 q11EdgeS000G031082P06LogP2 q11EdgeS000G031082P06LogP1_exact hBridge19
theorem q11EdgeS000G031082P06LogP3_exact : (q11EdgeS000G031082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P06LogP3 := by
  have hBridge1 : q11EdgeS000G031082P06LogP3 = N3.frac (4276908142050508039718548589687857896901289710668354811011321) (109203840247685623393466034922449576995977566232677882996929280006718431481) := rfl
  have hBridge2 : q11EdgeS000G031082P06LogP2 = N3.frac (26348341387024127045075478062080277419281) (22846794427537664441368425987797207250631411176721) := rfl
  have hBridge3 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt4 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge8 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge10 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge9.trans hBridge8
  have hInt11 : (22846794427537664441368425987797207250631411176721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109203840247685623393466034922449576995977566232677882996929280006718431481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26348341387024127045075478062080277419281 : Int) * (162321721858240916841 : Int) * (109203840247685623393466034922449576995977566232677882996929280006718431481 : Int) = (4276908142050508039718548589687857896901289710668354811011321 : Int) * 22846794427537664441368425987797207250631411176721 * 4779832050139174549171561 := rfl
  have hBridge15 : (q11EdgeS000G031082P06LogP2 * (q11EdgeS000G031082P06LogY ^ 2)) = N3.frac (4276908142050508039718548589687857896901289710668354811011321) (109203840247685623393466034922449576995977566232677882996929280006718431481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109203840247685623393466034922449576995977566232677882996929280006718431481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109203840247685623393466034922449576995977566232677882996929280006718431481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4276908142050508039718548589687857896901289710668354811011321 : Int) * 109203840247685623393466034922449576995977566232677882996929280006718431481 = (4276908142050508039718548589687857896901289710668354811011321 : Int) * 109203840247685623393466034922449576995977566232677882996929280006718431481 := rfl
  have hBridge19 : (q11EdgeS000G031082P06LogP2 * (q11EdgeS000G031082P06LogY ^ 2)) = q11EdgeS000G031082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P06LogY ^ 2) 2 q11EdgeS000G031082P06LogP2 q11EdgeS000G031082P06LogP3 q11EdgeS000G031082P06LogP2_exact hBridge19
theorem q11EdgeS000G031082P06LogP4_exact : (q11EdgeS000G031082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P06LogP4 := by
  have hBridge1 : q11EdgeS000G031082P06LogP4 = N3.frac (694235093847168499009617048438144731835972592397164347321355827090890417470556961) (521976015614166076254593529275046430826472888430937826948430104828353825333278704928588197892311841) := rfl
  have hBridge2 : q11EdgeS000G031082P06LogP3 = N3.frac (4276908142050508039718548589687857896901289710668354811011321) (109203840247685623393466034922449576995977566232677882996929280006718431481) := rfl
  have hBridge3 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt4 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge8 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge10 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge9.trans hBridge8
  have hInt11 : (109203840247685623393466034922449576995977566232677882996929280006718431481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (521976015614166076254593529275046430826472888430937826948430104828353825333278704928588197892311841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4276908142050508039718548589687857896901289710668354811011321 : Int) * (162321721858240916841 : Int) * (521976015614166076254593529275046430826472888430937826948430104828353825333278704928588197892311841 : Int) = (694235093847168499009617048438144731835972592397164347321355827090890417470556961 : Int) * 109203840247685623393466034922449576995977566232677882996929280006718431481 * 4779832050139174549171561 := rfl
  have hBridge15 : (q11EdgeS000G031082P06LogP3 * (q11EdgeS000G031082P06LogY ^ 2)) = N3.frac (694235093847168499009617048438144731835972592397164347321355827090890417470556961) (521976015614166076254593529275046430826472888430937826948430104828353825333278704928588197892311841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (521976015614166076254593529275046430826472888430937826948430104828353825333278704928588197892311841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (521976015614166076254593529275046430826472888430937826948430104828353825333278704928588197892311841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (694235093847168499009617048438144731835972592397164347321355827090890417470556961 : Int) * 521976015614166076254593529275046430826472888430937826948430104828353825333278704928588197892311841 = (694235093847168499009617048438144731835972592397164347321355827090890417470556961 : Int) * 521976015614166076254593529275046430826472888430937826948430104828353825333278704928588197892311841 := rfl
  have hBridge19 : (q11EdgeS000G031082P06LogP3 * (q11EdgeS000G031082P06LogY ^ 2)) = q11EdgeS000G031082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P06LogY ^ 2) 3 q11EdgeS000G031082P06LogP3 q11EdgeS000G031082P06LogP4 q11EdgeS000G031082P06LogP3_exact hBridge19
theorem q11EdgeS000G031082P06LogP5_exact : (q11EdgeS000G031082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P06LogP5 := by
  have hBridge1 : q11EdgeS000G031082P06LogP5 = N3.frac (112689435807689865182819405375247551046556202634698431300934133360409543487912930467041931331554680201) (2494957688836537221955919359840094805125970305018561139032583517168113293694715968667799878615157553750942820857137620753801) := rfl
  have hBridge2 : q11EdgeS000G031082P06LogP4 = N3.frac (694235093847168499009617048438144731835972592397164347321355827090890417470556961) (521976015614166076254593529275046430826472888430937826948430104828353825333278704928588197892311841) := rfl
  have hBridge3 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt4 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge8 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge10 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge9.trans hBridge8
  have hInt11 : (521976015614166076254593529275046430826472888430937826948430104828353825333278704928588197892311841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2494957688836537221955919359840094805125970305018561139032583517168113293694715968667799878615157553750942820857137620753801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (694235093847168499009617048438144731835972592397164347321355827090890417470556961 : Int) * (162321721858240916841 : Int) * (2494957688836537221955919359840094805125970305018561139032583517168113293694715968667799878615157553750942820857137620753801 : Int) = (112689435807689865182819405375247551046556202634698431300934133360409543487912930467041931331554680201 : Int) * 521976015614166076254593529275046430826472888430937826948430104828353825333278704928588197892311841 * 4779832050139174549171561 := rfl
  have hBridge15 : (q11EdgeS000G031082P06LogP4 * (q11EdgeS000G031082P06LogY ^ 2)) = N3.frac (112689435807689865182819405375247551046556202634698431300934133360409543487912930467041931331554680201) (2494957688836537221955919359840094805125970305018561139032583517168113293694715968667799878615157553750942820857137620753801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2494957688836537221955919359840094805125970305018561139032583517168113293694715968667799878615157553750942820857137620753801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2494957688836537221955919359840094805125970305018561139032583517168113293694715968667799878615157553750942820857137620753801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112689435807689865182819405375247551046556202634698431300934133360409543487912930467041931331554680201 : Int) * 2494957688836537221955919359840094805125970305018561139032583517168113293694715968667799878615157553750942820857137620753801 = (112689435807689865182819405375247551046556202634698431300934133360409543487912930467041931331554680201 : Int) * 2494957688836537221955919359840094805125970305018561139032583517168113293694715968667799878615157553750942820857137620753801 := rfl
  have hBridge19 : (q11EdgeS000G031082P06LogP4 * (q11EdgeS000G031082P06LogY ^ 2)) = q11EdgeS000G031082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P06LogY ^ 2) 4 q11EdgeS000G031082P06LogP4 q11EdgeS000G031082P06LogP5 q11EdgeS000G031082P06LogP4_exact hBridge19
theorem q11EdgeS000G031082P06LogP6_exact : (q11EdgeS000G031082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P06LogP6 := by
  have hBridge1 : q11EdgeS000G031082P06LogP6 = N3.frac (18291943255537928656619990765393443837491255792425328109606858913963353358772020465876234518514926775015798610630790165041) (11925478724842042436068811882021081161701710539190170687483015964314948634113341288304890986192838036447489924932680641436408602210464681564891853361) := rfl
  have hBridge2 : q11EdgeS000G031082P06LogP5 = N3.frac (112689435807689865182819405375247551046556202634698431300934133360409543487912930467041931331554680201) (2494957688836537221955919359840094805125970305018561139032583517168113293694715968667799878615157553750942820857137620753801) := rfl
  have hBridge3 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hInt4 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge8 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge10 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge9.trans hBridge8
  have hInt11 : (2494957688836537221955919359840094805125970305018561139032583517168113293694715968667799878615157553750942820857137620753801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11925478724842042436068811882021081161701710539190170687483015964314948634113341288304890986192838036447489924932680641436408602210464681564891853361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112689435807689865182819405375247551046556202634698431300934133360409543487912930467041931331554680201 : Int) * (162321721858240916841 : Int) * (11925478724842042436068811882021081161701710539190170687483015964314948634113341288304890986192838036447489924932680641436408602210464681564891853361 : Int) = (18291943255537928656619990765393443837491255792425328109606858913963353358772020465876234518514926775015798610630790165041 : Int) * 2494957688836537221955919359840094805125970305018561139032583517168113293694715968667799878615157553750942820857137620753801 * 4779832050139174549171561 := rfl
  have hBridge15 : (q11EdgeS000G031082P06LogP5 * (q11EdgeS000G031082P06LogY ^ 2)) = N3.frac (18291943255537928656619990765393443837491255792425328109606858913963353358772020465876234518514926775015798610630790165041) (11925478724842042436068811882021081161701710539190170687483015964314948634113341288304890986192838036447489924932680641436408602210464681564891853361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11925478724842042436068811882021081161701710539190170687483015964314948634113341288304890986192838036447489924932680641436408602210464681564891853361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11925478724842042436068811882021081161701710539190170687483015964314948634113341288304890986192838036447489924932680641436408602210464681564891853361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18291943255537928656619990765393443837491255792425328109606858913963353358772020465876234518514926775015798610630790165041 : Int) * 11925478724842042436068811882021081161701710539190170687483015964314948634113341288304890986192838036447489924932680641436408602210464681564891853361 = (18291943255537928656619990765393443837491255792425328109606858913963353358772020465876234518514926775015798610630790165041 : Int) * 11925478724842042436068811882021081161701710539190170687483015964314948634113341288304890986192838036447489924932680641436408602210464681564891853361 := rfl
  have hBridge19 : (q11EdgeS000G031082P06LogP5 * (q11EdgeS000G031082P06LogY ^ 2)) = q11EdgeS000G031082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P06LogY ^ 2) 5 q11EdgeS000G031082P06LogP5 q11EdgeS000G031082P06LogP6 q11EdgeS000G031082P06LogP5_exact hBridge19
def q11EdgeS000G031082P06LogPositive : QI := ⟨((749308439967 : Rat) / 1099511627776), ((749308439969 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P06LogPositive_exact : logPos q11EdgeS000G031082P06LogArgument q11EdgeS000G031082P06LogK = q11EdgeS000G031082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082P06LogArgument q11EdgeS000G031082P06LogK q11EdgeS000G031082P06LogDown q11EdgeS000G031082P06LogUp q11EdgeS000G031082P06LogY q11EdgeS000G031082P06LogH0 q11EdgeS000G031082P06LogP6 q11EdgeS000G031082P06LogPositive
    q11EdgeS000G031082P06LogDown_exact q11EdgeS000G031082P06LogUp_exact q11EdgeS000G031082P06LogY_exact q11EdgeS000G031082P06LogH0_exact q11EdgeS000G031082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P06LogDown = N3.frac (1086771073555) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P06LogUp = N3.frac (271692768389) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G031082P06LogY = N3.frac (-12740554221) (2186282701331) := rfl
  have hBridge7 : q11EdgeS000G031082P06LogH0 = N3.frac (960569583856149033164396057150993965892060788963558864926107109880899558152058488234084675065724035943564287198144190322375532) (960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385) := rfl
  have hBridge8 : q11EdgeS000G031082P06LogP6 = N3.frac (18291943255537928656619990765393443837491255792425328109606858913963353358772020465876234518514926775015798610630790165041) (11925478724842042436068811882021081161701710539190170687483015964314948634113341288304890986192838036447489924932680641436408602210464681564891853361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086771073555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086771073554 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186282701331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186282701330 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12740554221 : Int) * 1 < (0 : Int) * 2186282701331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12740554220 rfl
  have hBridge16 : q11EdgeS000G031082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G031082P06LogY) = N3.frac (12740554221) (2186282701331) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12740554221) (2186282701331))
  have hInt18 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12740554221 : Int) * (960569583856149033164396057150993965892060788963558864926107109880899558152058488234084675065724035943564287198144190322375532 : Int) * (2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435 : Int) = (-12238188866162673021287715172850853406491625115218260111716282791891205672891243732109646342980023818561933697047172227378368934969720572 : Int) * 2186282701331 * 960558710202066830453028953538436499973498567432146038527544654109723618072465647937102953266835658194112986029997983990213385 := rfl
  have hBridge22 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogH0) = N3.frac (-12238188866162673021287715172850853406491625115218260111716282791891205672891243732109646342980023818561933697047172227378368934969720572) (2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12238188866162673021287715172850853406491625115218260111716282791891205672891243732109646342980023818561933697047172227378368934969720572 : Int) * (2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435 : Int) = (-24476377732325346042575430345701706812983250230436520223432565583782411345782487464219292685960047637123867394094344454756737869939441144 : Int) * 1 * 2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogH0)) = N3.frac (-24476377732325346042575430345701706812983250230436520223432565583782411345782487464219292685960047637123867394094344454756737869939441144) (2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11925478724842042436068811882021081161701710539190170687483015964314948634113341288304890986192838036447489924932680641436408602210464681564891853361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26072467841213029793407857909624719394094411338464118911753341531645483798653824529821552743233150565609784107816227441082721210895780541808460477536962211523491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12740554221 : Int) * (18291943255537928656619990765393443837491255792425328109606858913963353358772020465876234518514926775015798610630790165041 : Int) * (26072467841213029793407857909624719394094411338464118911753341531645483798653824529821552743233150565609784107816227441082721210895780541808460477536962211523491 : Int) = (233049494854636238571696682939014461609475657036775213874161616986847277474417392723217846158451252974933450330358049109778399188061 : Int) * 2186282701331 * 11925478724842042436068811882021081161701710539190170687483015964314948634113341288304890986192838036447489924932680641436408602210464681564891853361 := rfl
  have hBridge32 : ((-q11EdgeS000G031082P06LogY) * q11EdgeS000G031082P06LogP6) = N3.frac (233049494854636238571696682939014461609475657036775213874161616986847277474417392723217846158451252974933450330358049109778399188061) (26072467841213029793407857909624719394094411338464118911753341531645483798653824529821552743233150565609784107816227441082721210895780541808460477536962211523491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186282701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12740554221 : Int) * (-12740554221 : Int) * (4779832050139174549171561 : Int) = (162321721858240916841 : Int) * 2186282701331 * 2186282701331 := rfl
  have hBridge37 : (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) = N3.frac (162321721858240916841) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G031082P06LogY ^ 2) = (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogY) := pow_two q11EdgeS000G031082P06LogY
  have hBridge39 : (q11EdgeS000G031082P06LogY ^ 2) = N3.frac (162321721858240916841) (4779832050139174549171561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4779832050139174549171561 - (162321721858240916841 : Int) * 1) * (4779832050139174549171561 : Int) = (4779669728417316308254720 : Int) * 1 * 4779832050139174549171561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G031082P06LogY ^ 2)) = N3.frac (4779669728417316308254720) (4779832050139174549171561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26072467841213029793407857909624719394094411338464118911753341531645483798653824529821552743233150565609784107816227441082721210895780541808460477536962211523491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4779832050139174549171561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26071582427702955504207268655016262153314898770905429951510197516107852686597017618266340207144385351063404257343119748066222321502235864103938197476086193848320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4779669728417316308254720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (233049494854636238571696682939014461609475657036775213874161616986847277474417392723217846158451252974933450330358049109778399188061 : Int) * 4779832050139174549171561 * (26071582427702955504207268655016262153314898770905429951510197516107852686597017618266340207144385351063404257343119748066222321502235864103938197476086193848320 : Int) = (233049494854636238571696682939014461609475657036775213874161616986847277474417392723217846158451252974933450330358049109778399188061 : Int) * 26072467841213029793407857909624719394094411338464118911753341531645483798653824529821552743233150565609784107816227441082721210895780541808460477536962211523491 * (4779669728417316308254720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G031082P06LogY) * q11EdgeS000G031082P06LogP6) / ((1 : Rat) - (q11EdgeS000G031082P06LogY ^ 2))) = N3.frac (233049494854636238571696682939014461609475657036775213874161616986847277474417392723217846158451252974933450330358049109778399188061) (26071582427702955504207268655016262153314898770905429951510197516107852686597017618266340207144385351063404257343119748066222321502235864103938197476086193848320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26071582427702955504207268655016262153314898770905429951510197516107852686597017618266340207144385351063404257343119748066222321502235864103938197476086193848320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13035791213851477752103634327508131076657449385452714975755098758053926343298508809133170103572192675531702128671559874033111160751117932051969098738043096924160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (233049494854636238571696682939014461609475657036775213874161616986847277474417392723217846158451252974933450330358049109778399188061 : Int) * (13035791213851477752103634327508131076657449385452714975755098758053926343298508809133170103572192675531702128671559874033111160751117932051969098738043096924160 : Int) = (233049494854636238571696682939014461609475657036775213874161616986847277474417392723217846158451252974933450330358049109778399188061 : Int) * 1 * 26071582427702955504207268655016262153314898770905429951510197516107852686597017618266340207144385351063404257343119748066222321502235864103938197476086193848320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G031082P06LogY) * q11EdgeS000G031082P06LogP6) / ((1 : Rat) - (q11EdgeS000G031082P06LogY ^ 2)))) = N3.frac (233049494854636238571696682939014461609475657036775213874161616986847277474417392723217846158451252974933450330358049109778399188061) (13035791213851477752103634327508131076657449385452714975755098758053926343298508809133170103572192675531702128671559874033111160751117932051969098738043096924160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G031082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G031082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G031082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G031082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271692768389 : Int) * 1099511627776 - (1086771073555 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G031082P06LogUp - q11EdgeS000G031082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086771073555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086771073555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086771073555 : Int) = (1 : Int) * 1099511627776 * (1086771073555 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G031082P06LogUp - q11EdgeS000G031082P06LogDown) / q11EdgeS000G031082P06LogDown) = N3.frac (1) (1086771073555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13035791213851477752103634327508131076657449385452714975755098758053926343298508809133170103572192675531702128671559874033111160751117932051969098738043096924160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (200751184693312757382395968643625218580524720535971810626628520874030465686797035660650819595011767203188212781542022060109911875567216153600324120565863692632064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24476377732325346042575430345701706812983250230436520223432565583782411345782487464219292685960047637123867394094344454756737869939441144 : Int) * 13035791213851477752103634327508131076657449385452714975755098758053926343298508809133170103572192675531702128671559874033111160751117932051969098738043096924160 - (233049494854636238571696682939014461609475657036775213874161616986847277474417392723217846158451252974933450330358049109778399188061 : Int) * 2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435) * (200751184693312757382395968643625218580524720535971810626628520874030465686797035660650819595011767203188212781542022060109911875567216153600324120565863692632064 : Int) = (-2339780034170062702430488647213180711147230315436453220241011535123653979086037883440663926842988929937249182302262502442522694516851421782254693571154363500133 : Int) * 2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435 * 13035791213851477752103634327508131076657449385452714975755098758053926343298508809133170103572192675531702128671559874033111160751117932051969098738043096924160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P06LogY) * q11EdgeS000G031082P06LogP6) / ((1 : Rat) - (q11EdgeS000G031082P06LogY ^ 2))))) = N3.frac (-2339780034170062702430488647213180711147230315436453220241011535123653979086037883440663926842988929937249182302262502442522694516851421782254693571154363500133) (200751184693312757382395968643625218580524720535971810626628520874030465686797035660650819595011767203188212781542022060109911875567216153600324120565863692632064) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G031082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (200751184693312757382395968643625218580524720535971810626628520874030465686797035660650819595011767203188212781542022060109911875567216153600324120565863692632064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (95725624415069941226194366761982545175802574413286118806185017048850281566046254949880037114625819779962641134997378377966838777335746838379060802729541632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2339780034170062702430488647213180711147230315436453220241011535123653979086037883440663926842988929937249182302262502442522694516851421782254693571154363500133 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 200751184693312757382395968643625218580524720535971810626628520874030465686797035660650819595011767203188212781542022060109911875567216153600324120565863692632064) * (95725624415069941226194366761982545175802574413286118806185017048850281566046254949880037114625819779962641134997378377966838777335746838379060802729541632000000000000000000000 : Int) = (65236252608331930238784687445031750762841813786991437933842072580527751124444066527355697719960053331133202616123553588327519884546832911362335428807310174729304264868844632919 : Int) * 200751184693312757382395968643625218580524720535971810626628520874030465686797035660650819595011767203188212781542022060109911875567216153600324120565863692632064 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P06LogY) * q11EdgeS000G031082P06LogP6) / ((1 : Rat) - (q11EdgeS000G031082P06LogY ^ 2))))) + ((q11EdgeS000G031082P06LogK : Rat) * L2.lo)) = N3.frac (65236252608331930238784687445031750762841813786991437933842072580527751124444066527355697719960053331133202616123553588327519884546832911362335428807310174729304264868844632919) (95725624415069941226194366761982545175802574413286118806185017048850281566046254949880037114625819779962641134997378377966838777335746838379060802729541632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13035791213851477752103634327508131076657449385452714975755098758053926343298508809133170103572192675531702128671559874033111160751117932051969098738043096924160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1003755923466563786911979843218126092902623602679859053133142604370152328433985178303254097975058836015941063907710110300549559377836080768001620602829318463160320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24476377732325346042575430345701706812983250230436520223432565583782411345782487464219292685960047637123867394094344454756737869939441144 : Int) * 13035791213851477752103634327508131076657449385452714975755098758053926343298508809133170103572192675531702128671559874033111160751117932051969098738043096924160 + (233049494854636238571696682939014461609475657036775213874161616986847277474417392723217846158451252974933450330358049109778399188061 : Int) * 2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435) * (1003755923466563786911979843218126092902623602679859053133142604370152328433985178303254097975058836015941063907710110300549559377836080768001620602829318463160320 : Int) = (-11698900170850313512152443200176281348122170837140976928596830587759018711766806480582430618240463918625967432135764203811120514444505758036133904949898342539271 : Int) * 2100052891727595858942241315053169042100269357916410901158490728037734582593281128083630652250475314051060724259090657838607809624913515435 * 13035791213851477752103634327508131076657449385452714975755098758053926343298508809133170103572192675531702128671559874033111160751117932051969098738043096924160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P06LogY) * q11EdgeS000G031082P06LogP6) / ((1 : Rat) - (q11EdgeS000G031082P06LogY ^ 2))))) = N3.frac (-11698900170850313512152443200176281348122170837140976928596830587759018711766806480582430618240463918625967432135764203811120514444505758036133904949898342539271) (1003755923466563786911979843218126092902623602679859053133142604370152328433985178303254097975058836015941063907710110300549559377836080768001620602829318463160320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1003755923466563786911979843218126092902623602679859053133142604370152328433985178303254097975058836015941063907710110300549559377836080768001620602829318463160320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086771073555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1003755923466563786911979843218126092902623602679859053133142604370152328433985178303254097975058836015941063907710110300549559377836080768001620602829318463160320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-11698900170850313512152443200176281348122170837140976928596830587759018711766806480582430618240463918625967432135764203811120514444505758036133904949898342539271 : Int) * 1086771073555 + (1 : Int) * 1003755923466563786911979843218126092902623602679859053133142604370152328433985178303254097975058836015941063907710110300549559377836080768001620602829318463160320) * (1003755923466563786911979843218126092902623602679859053133142604370152328433985178303254097975058836015941063907710110300549559377836080768001620602829318463160320 : Int) = (-11698900169926700482792801277118417094570207338954193794384539667088441437947537331278996038840458204259611948046969571127306810138232827372792073206234602250247 : Int) * 1003755923466563786911979843218126092902623602679859053133142604370152328433985178303254097975058836015941063907710110300549559377836080768001620602829318463160320 * 1086771073555 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P06LogY) * q11EdgeS000G031082P06LogP6) / ((1 : Rat) - (q11EdgeS000G031082P06LogY ^ 2))))) + ((q11EdgeS000G031082P06LogUp - q11EdgeS000G031082P06LogDown) / q11EdgeS000G031082P06LogDown)) = N3.frac (-11698900169926700482792801277118417094570207338954193794384539667088441437947537331278996038840458204259611948046969571127306810138232827372792073206234602250247) (1003755923466563786911979843218126092902623602679859053133142604370152328433985178303254097975058836015941063907710110300549559377836080768001620602829318463160320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G031082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1003755923466563786911979843218126092902623602679859053133142604370152328433985178303254097975058836015941063907710110300549559377836080768001620602829318463160320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (95725624415069941226194366761982545175802574413286118806185017048850281566046254949880037114625819779962641134997378377966838777335746838379060802729541632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11698900169926700482792801277118417094570207338954193794384539667088441437947537331278996038840458204259611948046969571127306810138232827372792073206234602250247 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1003755923466563786911979843218126092902623602679859053133142604370152328433985178303254097975058836015941063907710110300549559377836080768001620602829318463160320) * (95725624415069941226194366761982545175802574413286118806185017048850281566046254949880037114625819779962641134997378377966838777335746838379060802729541632000000000000000000000 : Int) = (65236252608420012841320259295084970581727419034626916754616450557060657419325486156480765995774917644614522812412559037346117270559266382263732271194259074572369490527531205801 : Int) * 1003755923466563786911979843218126092902623602679859053133142604370152328433985178303254097975058836015941063907710110300549559377836080768001620602829318463160320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P06LogY) * q11EdgeS000G031082P06LogP6) / ((1 : Rat) - (q11EdgeS000G031082P06LogY ^ 2))))) + ((q11EdgeS000G031082P06LogUp - q11EdgeS000G031082P06LogDown) / q11EdgeS000G031082P06LogDown)) + ((q11EdgeS000G031082P06LogK : Rat) * L2.hi)) = N3.frac (65236252608420012841320259295084970581727419034626916754616450557060657419325486156480765995774917644614522812412559037346117270559266382263732271194259074572369490527531205801) (95725624415069941226194366761982545175802574413286118806185017048850281566046254949880037114625819779962641134997378377966838777335746838379060802729541632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (95725624415069941226194366761982545175802574413286118806185017048850281566046254949880037114625819779962641134997378377966838777335746838379060802729541632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749308439967 : Int) * 95725624415069941226194366761982545175802574413286118806185017048850281566046254949880037114625819779962641134997378377966838777335746838379060802729541632000000000000000000000 ≤ (65236252608331930238784687445031750762841813786991437933842072580527751124444066527355697719960053331133202616123553588327519884546832911362335428807310174729304264868844632919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70341851568148025925672675490603621729382855734855865086301768775292957900336448865157065547740912728082230006408332171045702428824019972928996765845106289922413489210884358144 rfl
  have hInt115 : (65236252608331930238784687445031750762841813786991437933842072580527751124444066527355697719960053331133202616123553588327519884546832911362335428807310174729304264868844632919 : Int) * 1099511627776 < ((749308439967 : Int)+1) * 95725624415069941226194366761982545175802574413286118806185017048850281566046254949880037114625819779962641134997378377966838777335746838379060802729541632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25383772846921915300521691271378923446419718678430253719883248273557323665709806084722971566884907051880411128589046206921136348511726865450064036884435342077586510789115641855 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P06LogY) * q11EdgeS000G031082P06LogP6) / ((1 : Rat) - (q11EdgeS000G031082P06LogY ^ 2))))) + ((q11EdgeS000G031082P06LogK : Rat) * L2.lo))) = N3.frac (749308439967) 1099511627776 := root129_rdn_cert (749308439967 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (95725624415069941226194366761982545175802574413286118806185017048850281566046254949880037114625819779962641134997378377966838777335746838379060802729541632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749308439969 : Int)-1) * 95725624415069941226194366761982545175802574413286118806185017048850281566046254949880037114625819779962641134997378377966838777335746838379060802729541632000000000000000000000 < (65236252608420012841320259295084970581727419034626916754616450557060657419325486156480765995774917644614522812412559037346117270559266382263732271194259074572369490527531205801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71464072845711114494497824021476808716233174640379040091697680839589429651312232543616222565534203339307804653982747383988203017188645299570634087696601867245649032893563928575 rfl
  have hInt119 : (65236252608420012841320259295084970581727419034626916754616450557060657419325486156480765995774917644614522812412559037346117270559266382263732271194259074572369490527531205801 : Int) * 1099511627776 ≤ (749308439969 : Int) * 95725624415069941226194366761982545175802574413286118806185017048850281566046254949880037114625819779962641134997378377966838777335746838379060802729541632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24261551569358826731696542740505736459569399772907078714487336209260851914734022406263814549091616440654836481014630993978635760147101538808426715032939764754350967106436071424 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P06LogY) * q11EdgeS000G031082P06LogP6) / ((1 : Rat) - (q11EdgeS000G031082P06LogY ^ 2))))) + ((q11EdgeS000G031082P06LogUp - q11EdgeS000G031082P06LogDown) / q11EdgeS000G031082P06LogDown)) + ((q11EdgeS000G031082P06LogK : Rat) * L2.hi))) = N3.frac (749308439969) 1099511627776 := root129_rup_cert (749308439969 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G031082P06LogPositive.lo = N3.frac (749308439967) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G031082P06LogPositive.hi = N3.frac (749308439969) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749308439967 : Int) * 1099511627776 = (749308439967 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082P06LogY) * q11EdgeS000G031082P06LogP6) / ((1 : Rat) - (q11EdgeS000G031082P06LogY ^ 2))))) + ((q11EdgeS000G031082P06LogK : Rat) * L2.lo))) = q11EdgeS000G031082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749308439969 : Int) * 1099511627776 = (749308439969 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G031082P06LogY * q11EdgeS000G031082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082P06LogY) * q11EdgeS000G031082P06LogP6) / ((1 : Rat) - (q11EdgeS000G031082P06LogY ^ 2))))) + ((q11EdgeS000G031082P06LogUp - q11EdgeS000G031082P06LogDown) / q11EdgeS000G031082P06LogDown)) + ((q11EdgeS000G031082P06LogK : Rat) * L2.hi))) = q11EdgeS000G031082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G031082P06LogValue : QI := ⟨((749308439967 : Rat) / 1099511627776), ((749308439969 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G031082P06LogValue_exact : logI q11EdgeS000G031082P06LogArgument = q11EdgeS000G031082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082P06LogArgument q11EdgeS000G031082P06LogK q11EdgeS000G031082P06LogPositive q11EdgeS000G031082P06LogValue q11EdgeS000G031082P06LogK_exact q11EdgeS000G031082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P06LogArgument = N3.frac (49478361116957787932367466533018373422074401) (25029205641900528618149519113985010025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt7 : (0 : Int) * 25029205641900528618149519113985010025000000 < (49478361116957787932367466533018373422074401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49478361116957787932367466533018373422074400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P06LogPositive.lo = N3.frac (749308439967) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G031082P06LogPositive.hi = N3.frac (749308439969) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G031082P06LogValue.lo = N3.frac (749308439967) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G031082P06LogValue.hi = N3.frac (749308439969) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749308439967 : Int) * 1099511627776 = (749308439967 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G031082P06LogPositive.lo = q11EdgeS000G031082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749308439969 : Int) * 1099511627776 = (749308439969 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G031082P06LogPositive.hi = q11EdgeS000G031082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082P06AtanMagnitude : Rat := ((7028641747581495164049 : Rat) / 276688093550000000000)
def q11EdgeS000G031082P06AtanReduced : Rat := ((276688093550000000000 : Rat) / 7028641747581495164049)
def q11EdgeS000G031082P06AtanRatio : Rat := ((276688093550000000000 : Rat) / 7028641747581495164049)
def q11EdgeS000G031082P06AtanDown : Rat := ((43283152997 : Rat) / 1099511627776)
def q11EdgeS000G031082P06AtanUp : Rat := ((21641576499 : Rat) / 549755813888)
def q11EdgeS000G031082P06AtanIndex : Nat := 0
theorem q11EdgeS000G031082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082P06AtanArgument = q11EdgeS000G031082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082P06AtanArgument = N3.frac (7028641747581495164049) (276688093550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (0 : Int) * 276688093550000000000 ≤ (7028641747581495164049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7028641747581495164049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082P06AtanMagnitude = N3.frac (7028641747581495164049) (276688093550000000000) := rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7028641747581495164049 : Int) * 276688093550000000000 = (7028641747581495164049 : Int) * 276688093550000000000 := rfl
  have hBridge11 : q11EdgeS000G031082P06AtanArgument = q11EdgeS000G031082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082P06AtanMagnitude = q11EdgeS000G031082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G031082P06AtanMagnitude = N3.frac (7028641747581495164049) (276688093550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (1 : Int) * 276688093550000000000 < (7028641747581495164049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6751953654031495164048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7028641747581495164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7028641747581495164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 276688093550000000000 * (7028641747581495164049 : Int) = (276688093550000000000 : Int) * 1 * (7028641747581495164049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082P06AtanMagnitude) = N3.frac (276688093550000000000) (7028641747581495164049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082P06AtanReduced = N3.frac (276688093550000000000) (7028641747581495164049) := rfl
  have hInt14 : (7028641747581495164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7028641747581495164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (276688093550000000000 : Int) * 7028641747581495164049 = (276688093550000000000 : Int) * 7028641747581495164049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082P06AtanMagnitude) = q11EdgeS000G031082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082P06AtanIndex_exact : atIdx q11EdgeS000G031082P06AtanReduced = q11EdgeS000G031082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G031082P06AtanReduced = N3.frac (276688093550000000000) (7028641747581495164049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7028641747581495164049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7028641747581495164048 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (276688093550000000000 : Int) * 8 < (1 : Int) * 7028641747581495164049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4815136999181495164048 rfl
  have hBridge13 : q11EdgeS000G031082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082P06AtanIndex]
theorem q11EdgeS000G031082P06AtanRatio_exact : (q11EdgeS000G031082P06AtanReduced - (q11EdgeS000G031082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082P06AtanReduced * ((q11EdgeS000G031082P06AtanIndex : Rat) / 4)) = q11EdgeS000G031082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G031082P06AtanReduced = N3.frac (276688093550000000000) (7028641747581495164049) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7028641747581495164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7028641747581495164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((276688093550000000000 : Int) * 1 - (0 : Int) * 7028641747581495164049) * (7028641747581495164049 : Int) = (276688093550000000000 : Int) * 7028641747581495164049 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082P06AtanReduced - ((q11EdgeS000G031082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (276688093550000000000) (7028641747581495164049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7028641747581495164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276688093550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7028641747581495164049 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082P06AtanReduced * ((q11EdgeS000G031082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082P06AtanReduced * ((q11EdgeS000G031082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7028641747581495164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7028641747581495164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (276688093550000000000 : Int) * 1 * (7028641747581495164049 : Int) = (276688093550000000000 : Int) * 7028641747581495164049 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P06AtanReduced - ((q11EdgeS000G031082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P06AtanReduced * ((q11EdgeS000G031082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (276688093550000000000) (7028641747581495164049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082P06AtanRatio = N3.frac (276688093550000000000) (7028641747581495164049) := rfl
  have hInt35 : (7028641747581495164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7028641747581495164049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (276688093550000000000 : Int) * 7028641747581495164049 = (276688093550000000000 : Int) * 7028641747581495164049 := rfl
  have hBridge38 : ((q11EdgeS000G031082P06AtanReduced - ((q11EdgeS000G031082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082P06AtanReduced * ((q11EdgeS000G031082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082P06AtanDown_exact : rdn q11EdgeS000G031082P06AtanRatio = q11EdgeS000G031082P06AtanDown := by
  have hBridge1 : q11EdgeS000G031082P06AtanRatio = N3.frac (276688093550000000000) (7028641747581495164049) := rfl
  have hInt2 : 0 < (7028641747581495164049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43283152997 : Int) * 7028641747581495164049 ≤ (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3727356533251518995147 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 < ((43283152997 : Int)+1) * 7028641747581495164049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3301285214329976168901 rfl
  have hBridge5 : (rdn q11EdgeS000G031082P06AtanRatio) = N3.frac (43283152997) 1099511627776 := root129_rdn_cert (43283152997 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43283152997 : Int) * 1099511627776 = (43283152997 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082P06AtanRatio) = q11EdgeS000G031082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082P06AtanUp_exact : rup q11EdgeS000G031082P06AtanRatio = q11EdgeS000G031082P06AtanUp := by
  have hBridge1 : q11EdgeS000G031082P06AtanRatio = N3.frac (276688093550000000000) (7028641747581495164049) := rfl
  have hInt2 : 0 < (7028641747581495164049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43283152998 : Int)-1) * 7028641747581495164049 < (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3727356533251518995146 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 ≤ (43283152998 : Int) * 7028641747581495164049 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3301285214329976168902 rfl
  have hBridge5 : (rup q11EdgeS000G031082P06AtanRatio) = N3.frac (43283152998) 1099511627776 := root129_rup_cert (43283152998 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082P06AtanUp = N3.frac (21641576499) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43283152998 : Int) * 549755813888 = (21641576499 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082P06AtanRatio) = q11EdgeS000G031082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082P06AtanH0 : Rat := ((1277554034759642400354682783921563193122847956052921411308683748095725377054573306798037847801432541476494312244339740566139 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G031082P06AtanH1 : Rat := ((352110526620507631670463913851360146122932816376626327133948146087096002420691624113216239433524109 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G031082P06AtanH2 : Rat := ((174724475145378771393086991258297497327979171981296793356300946115955663659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G031082P06AtanH3 : Rat := ((144514490567408366116304143345663241342233380103759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G031082P06AtanH4 : Rat := ((13281323133760665531029855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G031082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082P06AtanP1 : Rat := ((1873431333361710082009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G031082P06AtanP2 : Rat := ((3509744960821434891326154559420957505476081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G031082P06AtanP3 : Rat := ((6575266181711243681039263580566669496075173030305030325097926729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G031082P06AtanP4 : Rat := ((12318309690011455540274992642905463597478286680487351898974129788623202765102463118561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G031082P06AtanP5 : Rat := ((23077507347320634746273917605185900651683928944259599998531077737880549359767501869154518769715597200069049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G031082P06AtanP6 : Rat := ((43234125360355557806280709082708263214839292705132665605670343713658394589945455311577617227986753065103184608955703494252639441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G031082P06AtanH6_exact : hsum (-q11EdgeS000G031082P06AtanDown ^ 2) 6 0 = q11EdgeS000G031082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43283152997 : Int) * (43283152997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06AtanDown ^ 2) = (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) := pow_two q11EdgeS000G031082P06AtanDown
  have hBridge8 : (q11EdgeS000G031082P06AtanDown ^ 2) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P06AtanDown ^ 2)) = N3.frac (-1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082P06AtanH5_exact : hsum (-q11EdgeS000G031082P06AtanDown ^ 2) 5 1 = q11EdgeS000G031082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43283152997 : Int) * (43283152997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06AtanDown ^ 2) = (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) := pow_two q11EdgeS000G031082P06AtanDown
  have hBridge8 : (q11EdgeS000G031082P06AtanDown ^ 2) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P06AtanDown ^ 2)) = N3.frac (-1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1873431333361710082009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH6)) = q11EdgeS000G031082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P06AtanDown ^ 2) 5 0 q11EdgeS000G031082P06AtanH6 q11EdgeS000G031082P06AtanH5 q11EdgeS000G031082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8a1435b9be6800dc : q11EdgeS000G031082P06AtanH4 = N3.frac (13281323133760665531029855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanH4_exact : hsum (-q11EdgeS000G031082P06AtanDown ^ 2) 4 2 = q11EdgeS000G031082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43283152997 : Int) * (43283152997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06AtanDown ^ 2) = (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) := pow_two q11EdgeS000G031082P06AtanDown
  have hBridge8 : (q11EdgeS000G031082P06AtanDown ^ 2) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P06AtanDown ^ 2)) = N3.frac (-1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P06AtanH4 = N3.frac (13281323133760665531029855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a1435b9be6800dc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1873431333361710082009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1873431333361710082009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH5) = N3.frac (-1873431333361710082009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1873431333361710082009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13281323133760665531029855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH5)) = N3.frac (13281323133760665531029855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13281323133760665531029855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13281323133760665531029855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH5)) = q11EdgeS000G031082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P06AtanDown ^ 2) 4 1 q11EdgeS000G031082P06AtanH5 q11EdgeS000G031082P06AtanH4 q11EdgeS000G031082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2003dde5cd7ec75f : q11EdgeS000G031082P06AtanH3 = N3.frac (144514490567408366116304143345663241342233380103759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanH3_exact : hsum (-q11EdgeS000G031082P06AtanDown ^ 2) 3 3 = q11EdgeS000G031082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43283152997 : Int) * (43283152997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06AtanDown ^ 2) = (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) := pow_two q11EdgeS000G031082P06AtanDown
  have hBridge8 : (q11EdgeS000G031082P06AtanDown ^ 2) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P06AtanDown ^ 2)) = N3.frac (-1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P06AtanH3 = N3.frac (144514490567408366116304143345663241342233380103759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2003dde5cd7ec75f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P06AtanH4 = N3.frac (13281323133760665531029855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a1435b9be6800dc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1873431333361710082009 : Int) * (13281323133760665531029855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-24881646907288969408665013321253943386277378695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH4) = N3.frac (-24881646907288969408665013321253943386277378695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-24881646907288969408665013321253943386277378695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144514490567408366116304143345663241342233380103759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH4)) = N3.frac (144514490567408366116304143345663241342233380103759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144514490567408366116304143345663241342233380103759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144514490567408366116304143345663241342233380103759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH4)) = q11EdgeS000G031082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P06AtanDown ^ 2) 3 2 q11EdgeS000G031082P06AtanH4 q11EdgeS000G031082P06AtanH3 q11EdgeS000G031082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2e1db41484042440 : q11EdgeS000G031082P06AtanH2 = N3.frac (174724475145378771393086991258297497327979171981296793356300946115955663659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanH2_exact : hsum (-q11EdgeS000G031082P06AtanDown ^ 2) 2 4 = q11EdgeS000G031082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43283152997 : Int) * (43283152997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06AtanDown ^ 2) = (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) := pow_two q11EdgeS000G031082P06AtanDown
  have hBridge8 : (q11EdgeS000G031082P06AtanDown ^ 2) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P06AtanDown ^ 2)) = N3.frac (-1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P06AtanH2 = N3.frac (174724475145378771393086991258297497327979171981296793356300946115955663659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e1db41484042440
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P06AtanH3 = N3.frac (144514490567408366116304143345663241342233380103759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2003dde5cd7ec75f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1873431333361710082009 : Int) * (144514490567408366116304143345663241342233380103759 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-38676853536255447131892263050287147788346761877896699547613562402738833 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH3) = N3.frac (-38676853536255447131892263050287147788346761877896699547613562402738833) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-38676853536255447131892263050287147788346761877896699547613562402738833 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174724475145378771393086991258297497327979171981296793356300946115955663659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH3)) = N3.frac (174724475145378771393086991258297497327979171981296793356300946115955663659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174724475145378771393086991258297497327979171981296793356300946115955663659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174724475145378771393086991258297497327979171981296793356300946115955663659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH3)) = q11EdgeS000G031082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P06AtanDown ^ 2) 2 3 q11EdgeS000G031082P06AtanH3 q11EdgeS000G031082P06AtanH2 q11EdgeS000G031082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4470873bfb87b261 : q11EdgeS000G031082P06AtanH1 = N3.frac (352110526620507631670463913851360146122932816376626327133948146087096002420691624113216239433524109) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanH1_exact : hsum (-q11EdgeS000G031082P06AtanDown ^ 2) 1 5 = q11EdgeS000G031082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43283152997 : Int) * (43283152997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06AtanDown ^ 2) = (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) := pow_two q11EdgeS000G031082P06AtanDown
  have hBridge8 : (q11EdgeS000G031082P06AtanDown ^ 2) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P06AtanDown ^ 2)) = N3.frac (-1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P06AtanH1 = N3.frac (352110526620507631670463913851360146122932816376626327133948146087096002420691624113216239433524109) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4470873bfb87b261
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P06AtanH2 = N3.frac (174724475145378771393086991258297497327979171981296793356300946115955663659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2e1db41484042440
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1873431333361710082009 : Int) * (174724475145378771393086991258297497327979171981296793356300946115955663659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-327334306442531924714667666615952786513429812221379907313719203570252333114066640572504911010931 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH2) = N3.frac (-327334306442531924714667666615952786513429812221379907313719203570252333114066640572504911010931) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-327334306442531924714667666615952786513429812221379907313719203570252333114066640572504911010931 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352110526620507631670463913851360146122932816376626327133948146087096002420691624113216239433524109 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH2)) = N3.frac (352110526620507631670463913851360146122932816376626327133948146087096002420691624113216239433524109) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352110526620507631670463913851360146122932816376626327133948146087096002420691624113216239433524109 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352110526620507631670463913851360146122932816376626327133948146087096002420691624113216239433524109 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH2)) = q11EdgeS000G031082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P06AtanDown ^ 2) 1 4 q11EdgeS000G031082P06AtanH2 q11EdgeS000G031082P06AtanH1 q11EdgeS000G031082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e5d912034b7f5349 : q11EdgeS000G031082P06AtanH0 = N3.frac (1277554034759642400354682783921563193122847956052921411308683748095725377054573306798037847801432541476494312244339740566139) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanH0_exact : hsum (-q11EdgeS000G031082P06AtanDown ^ 2) 0 6 = q11EdgeS000G031082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43283152997 : Int) * (43283152997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082P06AtanDown ^ 2) = (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) := pow_two q11EdgeS000G031082P06AtanDown
  have hBridge8 : (q11EdgeS000G031082P06AtanDown ^ 2) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082P06AtanDown ^ 2)) = N3.frac (-1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082P06AtanH0 = N3.frac (1277554034759642400354682783921563193122847956052921411308683748095725377054573306798037847801432541476494312244339740566139) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5d912034b7f5349
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082P06AtanH1 = N3.frac (352110526620507631670463913851360146122932816376626327133948146087096002420691624113216239433524109) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4470873bfb87b261
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1873431333361710082009 : Int) * (352110526620507631670463913851360146122932816376626327133948146087096002420691624113216239433524109 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-659654893377351524997206219927684670356411397544227542492633391895195843763084543636602072235685084277757882170268654981 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH1) = N3.frac (-659654893377351524997206219927684670356411397544227542492633391895195843763084543636602072235685084277757882170268654981) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-659654893377351524997206219927684670356411397544227542492633391895195843763084543636602072235685084277757882170268654981 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277554034759642400354682783921563193122847956052921411308683748095725377054573306798037847801432541476494312244339740566139 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH1)) = N3.frac (1277554034759642400354682783921563193122847956052921411308683748095725377054573306798037847801432541476494312244339740566139) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277554034759642400354682783921563193122847956052921411308683748095725377054573306798037847801432541476494312244339740566139 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277554034759642400354682783921563193122847956052921411308683748095725377054573306798037847801432541476494312244339740566139 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082P06AtanDown ^ 2)) * q11EdgeS000G031082P06AtanH1)) = q11EdgeS000G031082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082P06AtanDown ^ 2) 0 5 q11EdgeS000G031082P06AtanH1 q11EdgeS000G031082P06AtanH0 q11EdgeS000G031082P06AtanH1_exact hBridge33
theorem q11EdgeS000G031082P06AtanP0_exact : (q11EdgeS000G031082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G031082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e31d3a66a29e7ebc : q11EdgeS000G031082P06AtanP1 = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanP1_exact : (q11EdgeS000G031082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G031082P06AtanP1 = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e31d3a66a29e7ebc
  have hBridge2 : q11EdgeS000G031082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43283152997 : Int) * (43283152997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P06AtanDown ^ 2) = (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) := pow_two q11EdgeS000G031082P06AtanDown
  have hBridge10 : (q11EdgeS000G031082P06AtanDown ^ 2) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1873431333361710082009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P06AtanP0 * (q11EdgeS000G031082P06AtanDown ^ 2)) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1873431333361710082009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1873431333361710082009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P06AtanP0 * (q11EdgeS000G031082P06AtanDown ^ 2)) = q11EdgeS000G031082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P06AtanDown ^ 2) 0 q11EdgeS000G031082P06AtanP0 q11EdgeS000G031082P06AtanP1 q11EdgeS000G031082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c2e98574d90d6c2b : q11EdgeS000G031082P06AtanP2 = N3.frac (3509744960821434891326154559420957505476081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanP2_exact : (q11EdgeS000G031082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G031082P06AtanP2 = N3.frac (3509744960821434891326154559420957505476081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2e98574d90d6c2b
  have hBridge2 : q11EdgeS000G031082P06AtanP1 = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e31d3a66a29e7ebc
  have hBridge3 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43283152997 : Int) * (43283152997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P06AtanDown ^ 2) = (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) := pow_two q11EdgeS000G031082P06AtanDown
  have hBridge10 : (q11EdgeS000G031082P06AtanDown ^ 2) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1873431333361710082009 : Int) * (1873431333361710082009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3509744960821434891326154559420957505476081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P06AtanP1 * (q11EdgeS000G031082P06AtanDown ^ 2)) = N3.frac (3509744960821434891326154559420957505476081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3509744960821434891326154559420957505476081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3509744960821434891326154559420957505476081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P06AtanP1 * (q11EdgeS000G031082P06AtanDown ^ 2)) = q11EdgeS000G031082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P06AtanDown ^ 2) 1 q11EdgeS000G031082P06AtanP1 q11EdgeS000G031082P06AtanP2 q11EdgeS000G031082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_03114877a9ab864c : q11EdgeS000G031082P06AtanP3 = N3.frac (6575266181711243681039263580566669496075173030305030325097926729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanP3_exact : (q11EdgeS000G031082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G031082P06AtanP3 = N3.frac (6575266181711243681039263580566669496075173030305030325097926729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03114877a9ab864c
  have hBridge2 : q11EdgeS000G031082P06AtanP2 = N3.frac (3509744960821434891326154559420957505476081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2e98574d90d6c2b
  have hBridge3 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43283152997 : Int) * (43283152997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P06AtanDown ^ 2) = (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) := pow_two q11EdgeS000G031082P06AtanDown
  have hBridge10 : (q11EdgeS000G031082P06AtanDown ^ 2) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3509744960821434891326154559420957505476081 : Int) * (1873431333361710082009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6575266181711243681039263580566669496075173030305030325097926729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P06AtanP2 * (q11EdgeS000G031082P06AtanDown ^ 2)) = N3.frac (6575266181711243681039263580566669496075173030305030325097926729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6575266181711243681039263580566669496075173030305030325097926729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6575266181711243681039263580566669496075173030305030325097926729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P06AtanP2 * (q11EdgeS000G031082P06AtanDown ^ 2)) = q11EdgeS000G031082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P06AtanDown ^ 2) 2 q11EdgeS000G031082P06AtanP2 q11EdgeS000G031082P06AtanP3 q11EdgeS000G031082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ea0a5504ac1d8ee9 : q11EdgeS000G031082P06AtanP4 = N3.frac (12318309690011455540274992642905463597478286680487351898974129788623202765102463118561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanP4_exact : (q11EdgeS000G031082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G031082P06AtanP4 = N3.frac (12318309690011455540274992642905463597478286680487351898974129788623202765102463118561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea0a5504ac1d8ee9
  have hBridge2 : q11EdgeS000G031082P06AtanP3 = N3.frac (6575266181711243681039263580566669496075173030305030325097926729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03114877a9ab864c
  have hBridge3 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43283152997 : Int) * (43283152997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P06AtanDown ^ 2) = (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) := pow_two q11EdgeS000G031082P06AtanDown
  have hBridge10 : (q11EdgeS000G031082P06AtanDown ^ 2) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6575266181711243681039263580566669496075173030305030325097926729 : Int) * (1873431333361710082009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12318309690011455540274992642905463597478286680487351898974129788623202765102463118561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P06AtanP3 * (q11EdgeS000G031082P06AtanDown ^ 2)) = N3.frac (12318309690011455540274992642905463597478286680487351898974129788623202765102463118561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12318309690011455540274992642905463597478286680487351898974129788623202765102463118561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12318309690011455540274992642905463597478286680487351898974129788623202765102463118561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P06AtanP3 * (q11EdgeS000G031082P06AtanDown ^ 2)) = q11EdgeS000G031082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P06AtanDown ^ 2) 3 q11EdgeS000G031082P06AtanP3 q11EdgeS000G031082P06AtanP4 q11EdgeS000G031082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ef770beed9aac7df : q11EdgeS000G031082P06AtanP5 = N3.frac (23077507347320634746273917605185900651683928944259599998531077737880549359767501869154518769715597200069049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanP5_exact : (q11EdgeS000G031082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G031082P06AtanP5 = N3.frac (23077507347320634746273917605185900651683928944259599998531077737880549359767501869154518769715597200069049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ef770beed9aac7df
  have hBridge2 : q11EdgeS000G031082P06AtanP4 = N3.frac (12318309690011455540274992642905463597478286680487351898974129788623202765102463118561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ea0a5504ac1d8ee9
  have hBridge3 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43283152997 : Int) * (43283152997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P06AtanDown ^ 2) = (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) := pow_two q11EdgeS000G031082P06AtanDown
  have hBridge10 : (q11EdgeS000G031082P06AtanDown ^ 2) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12318309690011455540274992642905463597478286680487351898974129788623202765102463118561 : Int) * (1873431333361710082009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (23077507347320634746273917605185900651683928944259599998531077737880549359767501869154518769715597200069049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P06AtanP4 * (q11EdgeS000G031082P06AtanDown ^ 2)) = N3.frac (23077507347320634746273917605185900651683928944259599998531077737880549359767501869154518769715597200069049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23077507347320634746273917605185900651683928944259599998531077737880549359767501869154518769715597200069049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (23077507347320634746273917605185900651683928944259599998531077737880549359767501869154518769715597200069049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P06AtanP4 * (q11EdgeS000G031082P06AtanDown ^ 2)) = q11EdgeS000G031082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P06AtanDown ^ 2) 4 q11EdgeS000G031082P06AtanP4 q11EdgeS000G031082P06AtanP5 q11EdgeS000G031082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d0415fcbe5e07c34 : q11EdgeS000G031082P06AtanP6 = N3.frac (43234125360355557806280709082708263214839292705132665605670343713658394589945455311577617227986753065103184608955703494252639441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanP6_exact : (q11EdgeS000G031082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G031082P06AtanP6 = N3.frac (43234125360355557806280709082708263214839292705132665605670343713658394589945455311577617227986753065103184608955703494252639441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d0415fcbe5e07c34
  have hBridge2 : q11EdgeS000G031082P06AtanP5 = N3.frac (23077507347320634746273917605185900651683928944259599998531077737880549359767501869154518769715597200069049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ef770beed9aac7df
  have hBridge3 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43283152997 : Int) * (43283152997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1873431333361710082009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082P06AtanDown ^ 2) = (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanDown) := pow_two q11EdgeS000G031082P06AtanDown
  have hBridge10 : (q11EdgeS000G031082P06AtanDown ^ 2) = N3.frac (1873431333361710082009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23077507347320634746273917605185900651683928944259599998531077737880549359767501869154518769715597200069049 : Int) * (1873431333361710082009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (43234125360355557806280709082708263214839292705132665605670343713658394589945455311577617227986753065103184608955703494252639441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082P06AtanP5 * (q11EdgeS000G031082P06AtanDown ^ 2)) = N3.frac (43234125360355557806280709082708263214839292705132665605670343713658394589945455311577617227986753065103184608955703494252639441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43234125360355557806280709082708263214839292705132665605670343713658394589945455311577617227986753065103184608955703494252639441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (43234125360355557806280709082708263214839292705132665605670343713658394589945455311577617227986753065103184608955703494252639441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082P06AtanP5 * (q11EdgeS000G031082P06AtanDown ^ 2)) = q11EdgeS000G031082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082P06AtanDown ^ 2) 5 q11EdgeS000G031082P06AtanP5 q11EdgeS000G031082P06AtanP6 q11EdgeS000G031082P06AtanP5_exact hBridge19
def q11EdgeS000G031082P06AtanSeries : QI := ⟨((869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789 : Rat) / (6435 * 2 ^ 520)), ((869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G031082P06AtanShifted : QI := ⟨((869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789 : Rat) / (6435 * 2 ^ 520)), ((869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS000G031082P06AtanPositive : QI := ⟨((645177837426764736034214693404872086250557148409797605970000701854962765415418334900269071066910533756840315748398022499934801074913422557269646410887044315133600049510812401 : Rat) / (122737884521484375 * 2 ^ 520)), ((645177837427147892884730383491301713767180277622208691736534876865665319005726813525867359313868124230896886904976310826751782364567092552716764753531014383495355128401294607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS000G031082P06AtanValue : QI := ⟨((1683848010559 : Rat) / 1099511627776), ((1683848010561 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9c18cbc9cc7c88bb : q11EdgeS000G031082P06AtanSeries.lo = N3.frac (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fcb4f3975e5c1425 : q11EdgeS000G031082P06AtanSeries.hi = N3.frac (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanSeries_exact : atser q11EdgeS000G031082P06AtanRatio = q11EdgeS000G031082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082P06AtanRatio q11EdgeS000G031082P06AtanDown q11EdgeS000G031082P06AtanUp q11EdgeS000G031082P06AtanH0 q11EdgeS000G031082P06AtanP6 q11EdgeS000G031082P06AtanSeries
    q11EdgeS000G031082P06AtanDown_exact q11EdgeS000G031082P06AtanUp_exact q11EdgeS000G031082P06AtanH0_exact q11EdgeS000G031082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P06AtanDown = N3.frac (43283152997) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082P06AtanUp = N3.frac (21641576499) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G031082P06AtanH0 = N3.frac (1277554034759642400354682783921563193122847956052921411308683748095725377054573306798037847801432541476494312244339740566139) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e5d912034b7f5349
  have hBridge7 : q11EdgeS000G031082P06AtanP6 = N3.frac (43234125360355557806280709082708263214839292705132665605670343713658394589945455311577617227986753065103184608955703494252639441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d0415fcbe5e07c34
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (43283152997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43283152997 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (43283152997 : Int) * (1277554034759642400354682783921563193122847956052921411308683748095725377054573306798037847801432541476494312244339740566139 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (55296566748436258135560062001878911335340086298207329674490924663514688896748609656691692345786004768501651596072047438171481734568583 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanH0) = N3.frac (55296566748436258135560062001878911335340086298207329674490924663514688896748609656691692345786004768501651596072047438171481734568583) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43283152997 : Int) * (43234125360355557806280709082708263214839292705132665605670343713658394589945455311577617227986753065103184608955703494252639441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1871309262663747366848525618756509283844036186923523172592669157703853451630006220135840311919653663206119841021365330737504503095879554677 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanP6) = N3.frac (1871309262663747366848525618756509283844036186923523172592669157703853451630006220135840311919653663206119841021365330737504503095879554677) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1871309262663747366848525618756509283844036186923523172592669157703853451630006220135840311919653663206119841021365330737504503095879554677 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1871309262663747366848525618756509283844036186923523172592669157703853451630006220135840311919653663206119841021365330737504503095879554677 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanP6) / (13 : Rat)) = N3.frac (1871309262663747366848525618756509283844036186923523172592669157703853451630006220135840311919653663206119841021365330737504503095879554677) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((55296566748436258135560062001878911335340086298207329674490924663514688896748609656691692345786004768501651596072047438171481734568583 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1871309262663747366848525618756509283844036186923523172592669157703853451630006220135840311919653663206119841021365330737504503095879554677 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanH0) - ((q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanP6) / (13 : Rat))) = N3.frac (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((55296566748436258135560062001878911335340086298207329674490924663514688896748609656691692345786004768501651596072047438171481734568583 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1871309262663747366848525618756509283844036186923523172592669157703853451630006220135840311919653663206119841021365330737504503095879554677 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (869042814616968596692846346595113289603408841277030793305891314620844068219179821878212863960768380099719224995297423545509920970824146096781006145865273257019 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanH0) + ((q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanP6) / (13 : Rat))) = N3.frac (869042814616968596692846346595113289603408841277030793305891314620844068219179821878212863960768380099719224995297423545509920970824146096781006145865273257019) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21641576499 : Int) * 1099511627776 - (43283152997 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G031082P06AtanUp - q11EdgeS000G031082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((869042814616968596692846346595113289603408841277030793305891314620844068219179821878212863960768380099719224995297423545509920970824146096781006145865273257019 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanH0) + ((q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P06AtanUp - q11EdgeS000G031082P06AtanDown)) = N3.frac (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082P06AtanSeries.lo = N3.frac (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c18cbc9cc7c88bb
  have hBridge52 : q11EdgeS000G031082P06AtanSeries.hi = N3.frac (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcb4f3975e5c1425
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanH0) - ((q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanP6) / (13 : Rat))) = q11EdgeS000G031082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanH0) + ((q11EdgeS000G031082P06AtanDown * q11EdgeS000G031082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G031082P06AtanUp - q11EdgeS000G031082P06AtanDown)) = q11EdgeS000G031082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2a38b4f134f43b93 : q11EdgeS000G031082P06AtanShifted.lo = N3.frac (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d3e17eac46edd55 : q11EdgeS000G031082P06AtanShifted.hi = N3.frac (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanShifted_exact : atanS q11EdgeS000G031082P06AtanReduced = q11EdgeS000G031082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082P06AtanReduced q11EdgeS000G031082P06AtanRatio q11EdgeS000G031082P06AtanIndex q11EdgeS000G031082P06AtanSeries q11EdgeS000G031082P06AtanShifted
    q11EdgeS000G031082P06AtanIndex_exact q11EdgeS000G031082P06AtanRatio_exact q11EdgeS000G031082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P06AtanSeries.lo = N3.frac (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c18cbc9cc7c88bb
  have hBridge5 : q11EdgeS000G031082P06AtanSeries.hi = N3.frac (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcb4f3975e5c1425
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082P06AtanSeries.lo) = N3.frac (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082P06AtanSeries.hi) = N3.frac (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082P06AtanShifted.lo = N3.frac (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a38b4f134f43b93
  have hBridge17 : q11EdgeS000G031082P06AtanShifted.hi = N3.frac (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d3e17eac46edd55
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082P06AtanSeries.lo) = q11EdgeS000G031082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082P06AtanSeries.hi) = q11EdgeS000G031082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6d7e3ff2c38af5c3 : q11EdgeS000G031082P06AtanPositive.lo = N3.frac (645177837426764736034214693404872086250557148409797605970000701854962765415418334900269071066910533756840315748398022499934801074913422557269646410887044315133600049510812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02c71ae9bfe09b40 : q11EdgeS000G031082P06AtanPositive.hi = N3.frac (645177837427147892884730383491301713767180277622208691736534876865665319005726813525867359313868124230896886904976310826751782364567092552716764753531014383495355128401294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082P06AtanPositive_exact : atanP q11EdgeS000G031082P06AtanMagnitude = q11EdgeS000G031082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082P06AtanMagnitude q11EdgeS000G031082P06AtanReduced q11EdgeS000G031082P06AtanShifted q11EdgeS000G031082P06AtanPositive
    q11EdgeS000G031082P06AtanReduced_exact q11EdgeS000G031082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P06AtanMagnitude = N3.frac (7028641747581495164049) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (1 : Int) * 276688093550000000000 < (7028641747581495164049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6751953654031495164048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082P06AtanShifted.lo = N3.frac (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a38b4f134f43b93
  have hBridge24 : q11EdgeS000G031082P06AtanShifted.hi = N3.frac (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d3e17eac46edd55
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (869042814637057048614129756604053867777127866454523022353940403976622743254369089017518055726242549872932795829710909847276172589156353820277226261811250539579 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (645177837426764736034214693404872086250557148409797605970000701854962765415418334900269071066910533756840315748398022499934801074913422557269646410887044315133600049510812401 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P06AtanShifted.hi) = N3.frac (645177837426764736034214693404872086250557148409797605970000701854962765415418334900269071066910533756840315748398022499934801074913422557269646410887044315133600049510812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (869042814616968594840250176558003396423368478708086602300295489566556127352437355751397946847062222165237316194840296971451278359672468666651548080944514126789 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (645177837427147892884730383491301713767180277622208691736534876865665319005726813525867359313868124230896886904976310826751782364567092552716764753531014383495355128401294607 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P06AtanShifted.lo) = N3.frac (645177837427147892884730383491301713767180277622208691736534876865665319005726813525867359313868124230896886904976310826751782364567092552716764753531014383495355128401294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082P06AtanPositive.lo = N3.frac (645177837426764736034214693404872086250557148409797605970000701854962765415418334900269071066910533756840315748398022499934801074913422557269646410887044315133600049510812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d7e3ff2c38af5c3
  have hBridge46 : q11EdgeS000G031082P06AtanPositive.hi = N3.frac (645177837427147892884730383491301713767180277622208691736534876865665319005726813525867359313868124230896886904976310826751782364567092552716764753531014383495355128401294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02c71ae9bfe09b40
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (645177837426764736034214693404872086250557148409797605970000701854962765415418334900269071066910533756840315748398022499934801074913422557269646410887044315133600049510812401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (645177837426764736034214693404872086250557148409797605970000701854962765415418334900269071066910533756840315748398022499934801074913422557269646410887044315133600049510812401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082P06AtanShifted.hi) = q11EdgeS000G031082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (645177837427147892884730383491301713767180277622208691736534876865665319005726813525867359313868124230896886904976310826751782364567092552716764753531014383495355128401294607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (645177837427147892884730383491301713767180277622208691736534876865665319005726813525867359313868124230896886904976310826751782364567092552716764753531014383495355128401294607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082P06AtanShifted.lo) = q11EdgeS000G031082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082P06AtanValue_exact : atanI q11EdgeS000G031082P06AtanArgument = q11EdgeS000G031082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082P06AtanArgument q11EdgeS000G031082P06AtanMagnitude q11EdgeS000G031082P06AtanPositive q11EdgeS000G031082P06AtanValue
    q11EdgeS000G031082P06AtanMagnitude_exact q11EdgeS000G031082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P06AtanArgument = N3.frac (7028641747581495164049) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (0 : Int) * 276688093550000000000 ≤ (7028641747581495164049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7028641747581495164049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082P06AtanPositive.lo = N3.frac (645177837426764736034214693404872086250557148409797605970000701854962765415418334900269071066910533756840315748398022499934801074913422557269646410887044315133600049510812401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d7e3ff2c38af5c3
  have hBridge10 : q11EdgeS000G031082P06AtanPositive.hi = N3.frac (645177837427147892884730383491301713767180277622208691736534876865665319005726813525867359313868124230896886904976310826751782364567092552716764753531014383495355128401294607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02c71ae9bfe09b40
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1683848010559 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (645177837426764736034214693404872086250557148409797605970000701854962765415418334900269071066910533756840315748398022499934801074913422557269646410887044315133600049510812401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 360118307248602748474823115938754730294765252361383084672995449658818512511196667051099490522078086034549672127329464913258010453500036423607384816725320548587535535676850176 rfl
  have hInt13 : (645177837426764736034214693404872086250557148409797605970000701854962765415418334900269071066910533756840315748398022499934801074913422557269646410887044315133600049510812401 : Int) * 1099511627776 < ((1683848010559 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 61167063987630710195874398042957280595516578964359353733504149415153907086084948162377370360265778990769444119887516225628250463955413662355996684027370651412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS000G031082P06AtanPositive.lo) = N3.frac (1683848010559) 1099511627776 := root129_rdn_cert (1683848010559 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1683848010561 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (645177837427147892884730383491301713767180277622208691736534876865665319005726813525867359313868124230896886904976310826751782364567092552716764753531014383495355128401294607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 360118348416401201762311480832700018473373193865176118217322770024794444519592224129212411408466271287795324478511054400014193522436184186622848811427953763696921888300204031 rfl
  have hInt17 : (645177837427147892884730383491301713767180277622208691736534876865665319005726813525867359313868124230896886904976310826751782364567092552716764753531014383495355128401294607 : Int) * 1099511627776 ≤ (1683848010561 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 61167022819832256908386033149011992416908637460566320189176829049177975077689391084264449473877593737523791768705926738872067395019265899340532689324737436303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS000G031082P06AtanPositive.hi) = N3.frac (1683848010561) 1099511627776 := root129_rup_cert (1683848010561 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082P06AtanValue.lo = N3.frac (1683848010559) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G031082P06AtanValue.hi = N3.frac (1683848010561) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683848010559 : Int) * 1099511627776 = (1683848010559 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082P06AtanPositive.lo) = q11EdgeS000G031082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683848010561 : Int) * 1099511627776 = (1683848010561 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082P06AtanPositive.hi) = q11EdgeS000G031082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082P06 : EV := ⟨⟨((-462616093033 : Rat) / 549755813888), ((-57827011629 : Rat) / 68719476736)⟩, ⟨((749308439967 : Rat) / 2199023255552), ((749308439969 : Rat) / 2199023255552)⟩, ⟨((1683848010559 : Rat) / 1099511627776), ((1683848010561 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G031082P06AtU_exact : edge q11EdgeS000G031082P06U q11EdgeS000G031082Y = q11EdgeS000G031082P06 := by
  refine q11Edge082_exact q11EdgeS000G031082P06U q11EdgeS000G031082Y q11EdgeS000G031082P06LogArgument q11EdgeS000G031082P06AtanArgument q11EdgeS000G031082P06LogValue q11EdgeS000G031082P06AtanValue q11EdgeS000G031082P06
    q11EdgeS000G031082P06LogArgument_exact q11EdgeS000G031082P06AtanArgument_exact q11EdgeS000G031082P06LogValue_exact q11EdgeS000G031082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082P06U = N3.frac (7028641747581495164049) (5002919711718401005000) := rfl
  have hBridge5 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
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
  have hInt17 : 0 < (5002919711718401005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002919711718401004999 rfl
  have hInt18 : (0 : Int) * 5002919711718401005000 ≤ (7028641747581495164049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7028641747581495164049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082P06LogValue.lo = N3.frac (749308439967) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G031082P06LogValue.hi = N3.frac (749308439969) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749308439967 : Int) * (2199023255552 : Int) = (749308439967 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.lo) = N3.frac (749308439967) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749308439969 : Int) * (2199023255552 : Int) = (749308439969 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.hi) = N3.frac (749308439969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082P06AtanValue.lo = N3.frac (1683848010559) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G031082P06AtanValue.hi = N3.frac (1683848010561) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749308439967 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449714815585 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449714815585) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7028641747581495164049 : Int) * (-1449714815585 : Int) * (2200307358345654300455785725952000 : Int) = (-2037905214981627876301573071380733 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2037905214981627876301573071380733) (2200307358345654300455785725952000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (661150047579824008550416384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (1683848010559 : Int) * (661150047579824008550416384 : Int) = (55997679792010814879140625 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082P06AtanValue.lo) = N3.frac (55997679792010814879140625) (661150047579824008550416384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (661150047579824008550416384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2200307358345654300455785725952000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2037905214981627876301573071380733 : Int) * 661150047579824008550416384 + (55997679792010814879140625 : Int) * 2200307358345654300455785725952000) * (2200307358345654300455785725952000 : Int) = (-1851544936633815884383793071380733 : Int) * 2200307358345654300455785725952000 * 661150047579824008550416384 := rfl
  have hBridge57 : ((q11EdgeS000G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P06AtanValue.lo)) = N3.frac (-1851544936633815884383793071380733) (2200307358345654300455785725952000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749308439969 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449714815583 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449714815583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7028641747581495164049 : Int) * (-1449714815583 : Int) * (11001536791728271502278928629760000 : Int) = (-10189526074894082098012702366575567 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10189526074894082098012702366575567) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (1683848010561 : Int) * (8594950618537712111155412992 : Int) = (727969837297005243721171875 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082P06AtanValue.hi) = N3.frac (727969837297005243721171875) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10189526074894082098012702366575567 : Int) * 8594950618537712111155412992 + (727969837297005243721171875 : Int) * 11001536791728271502278928629760000) * (11001536791728271502278928629760000 : Int) = (-9257724683153915386049602366575567 : Int) * 11001536791728271502278928629760000 * 8594950618537712111155412992 := rfl
  have hBridge77 : ((q11EdgeS000G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P06AtanValue.hi)) = N3.frac (-9257724683153915386049602366575567) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2200307358345654300455785725952000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-925232186066 : Int) * 2200307358345654300455785725952000 ≤ (-1851544936633815884383793071380733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 597680576711268773267448310792192 rfl
  have hInt80 : (-1851544936633815884383793071380733 : Int) * 1099511627776 < ((-925232186066 : Int)+1) * 2200307358345654300455785725952000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1602626781634385527188337415159807 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P06AtanValue.lo))) = N3.frac (-925232186066) 1099511627776 := root129_rdn_cert (-925232186066 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11001536791728271502278928629760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-925232186064 : Int)-1) * 11001536791728271502278928629760000 < (-9257724683153915386049602366575567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8659899854205025147916289214251007 rfl
  have hInt84 : (-9257724683153915386049602366575567 : Int) * 1099511627776 ≤ (-925232186064 : Int) * 11001536791728271502278928629760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2341636937523246354362639415508992 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P06AtanValue.hi))) = N3.frac (-925232186064) 1099511627776 := root129_rup_cert (-925232186064 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082P06.g.lo = N3.frac (-462616093033) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-925232186066 : Int) * 549755813888 = (-462616093033 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P06AtanValue.lo))) = q11EdgeS000G031082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082P06.g.hi = N3.frac (-57827011629) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-925232186064 : Int) * 68719476736 = (-57827011629 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082P06AtanValue.hi))) = q11EdgeS000G031082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082P06.l.lo = N3.frac (749308439967) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749308439967 : Int) * 2199023255552 = (749308439967 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.lo) = q11EdgeS000G031082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082P06.l.hi = N3.frac (749308439969) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749308439969 : Int) * 2199023255552 = (749308439969 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082P06LogValue.hi) = q11EdgeS000G031082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082P06.a.lo = N3.frac (1683848010559) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1683848010559 : Int) * 1099511627776 = (1683848010559 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G031082P06AtanValue.lo = q11EdgeS000G031082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082P06.a.hi = N3.frac (1683848010561) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1683848010561 : Int) * 1099511627776 = (1683848010561 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G031082P06AtanValue.hi = q11EdgeS000G031082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082P06_exact : edge (q11EdgeS000G031082X - pinnedEdge 6) q11EdgeS000G031082Y = q11EdgeS000G031082P06 := by
  rw [q11EdgeS000G031082P06U_exact]
  exact q11EdgeS000G031082P06AtU_exact

end Li2Lean.P0.Q11Data
end
