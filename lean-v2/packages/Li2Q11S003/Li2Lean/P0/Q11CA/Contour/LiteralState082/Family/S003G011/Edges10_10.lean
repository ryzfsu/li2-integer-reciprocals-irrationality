/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G011.Coordinates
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
def q11EdgeS003G011082F01U : Rat := ((76612084955853049861 : Rat) / 19764773452254445000)
def q11EdgeS003G011082F01LogArgument : Rat := ((5893329927219711127316559201575352119321 : Rat) / 390646269618942091866053022258025000000)
def q11EdgeS003G011082F01AtanArgument : Rat := ((76612084955853049861 : Rat) / 4890640646875000000)
theorem q11EdgeS003G011082F01U_exact : q11EdgeS003G011082X + frequencyEdge 1 = q11EdgeS003G011082F01U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 2 + (3 : Int) * 19764773452254445000) * (19764773452254445000 : Int) = (76612084955853049861 : Int) * 19764773452254445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G011082X + frequencyEdge 1) = N3.frac (76612084955853049861) (19764773452254445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082F01U = N3.frac (76612084955853049861) (19764773452254445000) := rfl
  have hInt9 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (76612084955853049861 : Int) * 19764773452254445000 = (76612084955853049861 : Int) * 19764773452254445000 := rfl
  have hBridge12 : (q11EdgeS003G011082X + frequencyEdge 1) = q11EdgeS003G011082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082F01LogArgument_exact : q11EdgeS003G011082F01U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082F01LogArgument := by
  have hBridge1 : q11EdgeS003G011082F01U = N3.frac (76612084955853049861) (19764773452254445000) := rfl
  have hInt2 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (76612084955853049861 : Int) * (76612084955853049861 : Int) * (390646269618942091866053022258025000000 : Int) = (5869411561282845208869293576575352119321 : Int) * 19764773452254445000 * 19764773452254445000 := rfl
  have hBridge6 : (q11EdgeS003G011082F01U * q11EdgeS003G011082F01U) = N3.frac (5869411561282845208869293576575352119321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01U ^ 2) = (q11EdgeS003G011082F01U * q11EdgeS003G011082F01U) := pow_two q11EdgeS003G011082F01U
  have hBridge8 : (q11EdgeS003G011082F01U ^ 2) = N3.frac (5869411561282845208869293576575352119321) (390646269618942091866053022258025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt10 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (978128129375000 : Int) * (978128129375000 : Int) * (15625850784757683674642120890321 : Int) = (956734637474636737890625000000 : Int) * 3952954690450889 * 3952954690450889 := rfl
  have hBridge14 : (q11EdgeS003G011082Y * q11EdgeS003G011082Y) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G011082Y ^ 2) = (q11EdgeS003G011082Y * q11EdgeS003G011082Y) := pow_two q11EdgeS003G011082Y
  have hBridge16 : (q11EdgeS003G011082Y ^ 2) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := hBridge15.trans hBridge14
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5869411561282845208869293576575352119321 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 390646269618942091866053022258025000000) * (390646269618942091866053022258025000000 : Int) = (5893329927219711127316559201575352119321 : Int) * 390646269618942091866053022258025000000 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082F01U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (5893329927219711127316559201575352119321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082F01LogArgument = N3.frac (5893329927219711127316559201575352119321) (390646269618942091866053022258025000000) := rfl
  have hInt23 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5893329927219711127316559201575352119321 : Int) * 390646269618942091866053022258025000000 = (5893329927219711127316559201575352119321 : Int) * 390646269618942091866053022258025000000 := rfl
  have hBridge26 : ((q11EdgeS003G011082F01U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082F01AtanArgument_exact : q11EdgeS003G011082F01U / q11EdgeS003G011082Y = q11EdgeS003G011082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G011082F01U = N3.frac (76612084955853049861) (19764773452254445000) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (76612084955853049861 : Int) * 3952954690450889 * (4890640646875000000 : Int) = (76612084955853049861 : Int) * 19764773452254445000 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082F01U / q11EdgeS003G011082Y) = N3.frac (76612084955853049861) (4890640646875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082F01AtanArgument = N3.frac (76612084955853049861) (4890640646875000000) := rfl
  have hInt10 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (76612084955853049861 : Int) * 4890640646875000000 = (76612084955853049861 : Int) * 4890640646875000000 := rfl
  have hBridge13 : (q11EdgeS003G011082F01U / q11EdgeS003G011082Y) = q11EdgeS003G011082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082F01LogK : Int := 4
def q11EdgeS003G011082F01LogDown : Rat := ((1036709115963 : Rat) / 1099511627776)
def q11EdgeS003G011082F01LogUp : Rat := ((259177278991 : Rat) / 274877906944)
def q11EdgeS003G011082F01LogY : Rat := ((-62802511813 : Rat) / 2136220743739)
theorem q11EdgeS003G011082F01LogK_exact : logRed q11EdgeS003G011082F01LogArgument = q11EdgeS003G011082F01LogK := by
  have hBridge1 : q11EdgeS003G011082F01LogArgument = N3.frac (5893329927219711127316559201575352119321) (390646269618942091866053022258025000000) := rfl
  have hInt2 : (390646269618942091866053022258025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-185270077450743673934794235004504864919 : Int) * 5893329927219711127316559201575352119321 + (2795003503102281375167849323093938616779 : Int) * 390646269618942091866053022258025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082F01LogArgument.num = (5893329927219711127316559201575352119321 : Int) ∧ q11EdgeS003G011082F01LogArgument.den = (390646269618942091866053022258025000000 : Nat) := N3.canonical hInt2 (-185270077450743673934794235004504864919) (2795003503102281375167849323093938616779) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 5893329927219711127316559201575352119321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5893329927219711127316559201575352119321 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5893329927219711127316559201575352119321 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 390646269618942091866053022258025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390646269618942091866053022258025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390646269618942091866053022258025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250340313903073469856848356128400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5893329927219711127316559201575352119321 : Int) * 1 * (6250340313903073469856848356128400000000 : Int) = (5893329927219711127316559201575352119321 : Int) * 390646269618942091866053022258025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082F01LogArgument / pow2z (4 : Int)) = N3.frac (5893329927219711127316559201575352119321) (6250340313903073469856848356128400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6250340313903073469856848356128400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250340313903073469856848356128399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5893329927219711127316559201575352119321 : Int) * 3 ≤ (4 : Int) * 6250340313903073469856848356128400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7321371473953160497477715819787543642037 rfl
  have hBridge42 : (q11EdgeS003G011082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6250340313903073469856848356128400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250340313903073469856848356128399999999 rfl
  have hInt45 : (2 : Int) * 6250340313903073469856848356128400000000 ≤ (5893329927219711127316559201575352119321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5179309153852986442235980892469256357963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G011082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 128 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G011082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5893329927219711127316559201575352119321 : Int) - (Nat.log2 390646269618942091866053022258025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G011082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G011082F01LogDown_exact : rdn (q11EdgeS003G011082F01LogArgument / pow2z q11EdgeS003G011082F01LogK) = q11EdgeS003G011082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G011082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G011082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F01LogArgument = N3.frac (5893329927219711127316559201575352119321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250340313903073469856848356128400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5893329927219711127316559201575352119321 : Int) * 1 * (6250340313903073469856848356128400000000 : Int) = (5893329927219711127316559201575352119321 : Int) * 390646269618942091866053022258025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F01LogArgument / pow2z q11EdgeS003G011082F01LogK) = N3.frac (5893329927219711127316559201575352119321) (6250340313903073469856848356128400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250340313903073469856848356128400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1036709115963 : Int) * 6250340313903073469856848356128400000000 ≤ (5893329927219711127316559201575352119321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4004976584397799120362954917354889860096 rfl
  have hInt18 : (5893329927219711127316559201575352119321 : Int) * 1099511627776 < ((1036709115963 : Int)+1) * 6250340313903073469856848356128400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2245363729505274349493893438773510139903 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082F01LogArgument / pow2z q11EdgeS003G011082F01LogK)) = N3.frac (1036709115963) 1099511627776 := root129_rdn_cert (1036709115963 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082F01LogDown = N3.frac (1036709115963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1036709115963 : Int) * 1099511627776 = (1036709115963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082F01LogArgument / pow2z q11EdgeS003G011082F01LogK)) = q11EdgeS003G011082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082F01LogUp_exact : rup (q11EdgeS003G011082F01LogArgument / pow2z q11EdgeS003G011082F01LogK) = q11EdgeS003G011082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G011082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G011082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F01LogArgument = N3.frac (5893329927219711127316559201575352119321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250340313903073469856848356128400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5893329927219711127316559201575352119321 : Int) * 1 * (6250340313903073469856848356128400000000 : Int) = (5893329927219711127316559201575352119321 : Int) * 390646269618942091866053022258025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F01LogArgument / pow2z q11EdgeS003G011082F01LogK) = N3.frac (5893329927219711127316559201575352119321) (6250340313903073469856848356128400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250340313903073469856848356128400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1036709115964 : Int)-1) * 6250340313903073469856848356128400000000 < (5893329927219711127316559201575352119321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4004976584397799120362954917354889860095 rfl
  have hInt18 : (5893329927219711127316559201575352119321 : Int) * 1099511627776 ≤ (1036709115964 : Int) * 6250340313903073469856848356128400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2245363729505274349493893438773510139904 rfl
  have hBridge19 : (rup (q11EdgeS003G011082F01LogArgument / pow2z q11EdgeS003G011082F01LogK)) = N3.frac (1036709115964) 1099511627776 := root129_rup_cert (1036709115964 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082F01LogUp = N3.frac (259177278991) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1036709115964 : Int) * 274877906944 = (259177278991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082F01LogArgument / pow2z q11EdgeS003G011082F01LogK)) = q11EdgeS003G011082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082F01LogY_exact : logCoordinate q11EdgeS003G011082F01LogDown = q11EdgeS003G011082F01LogY := by
  have hBridge1 : q11EdgeS003G011082F01LogDown = N3.frac (1036709115963) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1036709115963 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-62802511813 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082F01LogDown - (1 : Rat)) = N3.frac (-62802511813) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1036709115963 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2136220743739 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082F01LogDown + (1 : Rat)) = N3.frac (2136220743739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-62802511813 : Int) * 1099511627776 * (2136220743739 : Int) = (-62802511813 : Int) * 1099511627776 * (2136220743739 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082F01LogDown - (1 : Rat)) / (q11EdgeS003G011082F01LogDown + (1 : Rat))) = N3.frac (-62802511813) (2136220743739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082F01LogDown = ((q11EdgeS003G011082F01LogDown - (1 : Rat)) / (q11EdgeS003G011082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082F01LogDown = N3.frac (-62802511813) (2136220743739) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt23 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-62802511813 : Int) * 2136220743739 = (-62802511813 : Int) * 2136220743739 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082F01LogDown = q11EdgeS003G011082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082F01LogH0 : Rat := ((6859456161548345312031009226324629473276069083648149375965417768986432521428338057239503978645278904237253567702673065757182988 : Rat) / 6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465)
def q11EdgeS003G011082F01LogH1 : Rat := ((501159888114094724834780481560271995129657973967910339043885765346518734306089738861665950072129774467 : Rat) / 1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665)
def q11EdgeS003G011082F01LogH2 : Rat := ((65898907237708303418557335870150593733123479427842079289905388049984202199648 : Rat) / 329291110499140455206356026303183413635684571090087805820250361210572239958865)
def q11EdgeS003G011082F01LogH3 : Rat := ((2063059531153798088947300866673290782363794468738175 : Rat) / 14431708443481403288775052314769305583050609146346213)
def q11EdgeS003G011082F01LogH4 : Rat := ((50233327125199067425624052 : Rat) / 451780467532099824462311979)
def q11EdgeS003G011082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082F01LogP1 : Rat := ((3944155490022004546969 : Rat) / 4563439065980806307700121)
def q11EdgeS003G011082F01LogP2 : Rat := ((15556362529470718809465972619707310927086961 : Rat) / 20824976108919773865476265966478074434416463414641)
def q11EdgeS003G011082F01LogP3 : Rat := ((61356712675384533096548009954961358342524644433893661967671971209 : Rat) / 95033509523561458934013283204381937557196124412723753483477737723108871561)
def q11EdgeS003G011082F01LogP4 : Rat := ((242000415148320620739765470121094619941343303588467752454483245263418334260053256215521 : Rat) / 433679629937079365211458073549532010207874754254936978264369976668727930195057848552122441493158881)
def q11EdgeS003G011082F01LogP5 : Rat := ((954487265994853050072602560491085714864436661505384279280077131824354460843466573708544859097125823031305849 : Rat) / 1979070565374967183774711429195709997305256534616098216282746604136148319166280232055264183478924772645975508698494355924601)
def q11EdgeS003G011082F01LogP6 : Rat := ((3764646190329693029062996428001548310245538223552272507668030249728294033194920529715781597497156433998339598308256161511724921681 : Rat) / 9031367932364846513433964792158836968645523443133505670489291403344515082219150835058398744475294877742986285419118598357028042758315044222794576721)
theorem q11EdgeS003G011082F01LogH6_exact : hsum (q11EdgeS003G011082F01LogY ^ 2) 6 0 = q11EdgeS003G011082F01LogH6 := by
  have hBridge1 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt2 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge6 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge8 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082F01LogH5_exact : hsum (q11EdgeS003G011082F01LogY ^ 2) 5 1 = q11EdgeS003G011082F01LogH5 := by
  have hBridge1 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt2 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge6 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge8 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3944155490022004546969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4563439065980806307700121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH6)) = q11EdgeS003G011082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F01LogY ^ 2) 5 0 q11EdgeS003G011082F01LogH6 q11EdgeS003G011082F01LogH5 q11EdgeS003G011082F01LogH6_exact hBridge32
theorem q11EdgeS003G011082F01LogH4_exact : hsum (q11EdgeS003G011082F01LogY ^ 2) 4 2 = q11EdgeS003G011082F01LogH4 := by
  have hBridge1 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt2 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge6 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge8 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F01LogH4 = N3.frac (50233327125199067425624052) (451780467532099824462311979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50197829725788869384701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3944155490022004546969 : Int) * (1 : Int) * (50197829725788869384701331 : Int) = (3944155490022004546969 : Int) * 4563439065980806307700121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH5) = N3.frac (3944155490022004546969) (50197829725788869384701331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50197829725788869384701331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (451780467532099824462311979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50197829725788869384701331 + (3944155490022004546969 : Int) * 9) * (451780467532099824462311979 : Int) = (50233327125199067425624052 : Int) * 9 * 50197829725788869384701331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH5)) = N3.frac (50233327125199067425624052) (451780467532099824462311979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (451780467532099824462311979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (451780467532099824462311979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50233327125199067425624052 : Int) * 451780467532099824462311979 = (50233327125199067425624052 : Int) * 451780467532099824462311979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH5)) = q11EdgeS003G011082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F01LogY ^ 2) 4 1 q11EdgeS003G011082F01LogH5 q11EdgeS003G011082F01LogH4 q11EdgeS003G011082F01LogH5_exact hBridge32
theorem q11EdgeS003G011082F01LogH3_exact : hsum (q11EdgeS003G011082F01LogY ^ 2) 3 3 = q11EdgeS003G011082F01LogH3 := by
  have hBridge1 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt2 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge6 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge8 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F01LogH3 = N3.frac (2063059531153798088947300866673290782363794468738175) (14431708443481403288775052314769305583050609146346213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F01LogH4 = N3.frac (50233327125199067425624052) (451780467532099824462311979) := rfl
  have hInt19 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (451780467532099824462311979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2061672634783057612682150330681329369007229878049459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3944155490022004546969 : Int) * (50233327125199067425624052 : Int) * (2061672634783057612682150330681329369007229878049459 : Int) = (198128052962925180735790855994487622366370098388 : Int) * 4563439065980806307700121 * 451780467532099824462311979 := rfl
  have hBridge23 : ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH4) = N3.frac (198128052962925180735790855994487622366370098388) (2061672634783057612682150330681329369007229878049459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2061672634783057612682150330681329369007229878049459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14431708443481403288775052314769305583050609146346213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2061672634783057612682150330681329369007229878049459 + (198128052962925180735790855994487622366370098388 : Int) * 7) * (14431708443481403288775052314769305583050609146346213 : Int) = (2063059531153798088947300866673290782363794468738175 : Int) * 7 * 2061672634783057612682150330681329369007229878049459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH4)) = N3.frac (2063059531153798088947300866673290782363794468738175) (14431708443481403288775052314769305583050609146346213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14431708443481403288775052314769305583050609146346213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14431708443481403288775052314769305583050609146346213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2063059531153798088947300866673290782363794468738175 : Int) * 14431708443481403288775052314769305583050609146346213 = (2063059531153798088947300866673290782363794468738175 : Int) * 14431708443481403288775052314769305583050609146346213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH4)) = q11EdgeS003G011082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F01LogY ^ 2) 3 2 q11EdgeS003G011082F01LogH4 q11EdgeS003G011082F01LogH3 q11EdgeS003G011082F01LogH4_exact hBridge32
theorem q11EdgeS003G011082F01LogH2_exact : hsum (q11EdgeS003G011082F01LogY ^ 2) 2 4 = q11EdgeS003G011082F01LogH2 := by
  have hBridge1 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt2 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge6 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge8 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F01LogH2 = N3.frac (65898907237708303418557335870150593733123479427842079289905388049984202199648) (329291110499140455206356026303183413635684571090087805820250361210572239958865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F01LogH3 = N3.frac (2063059531153798088947300866673290782363794468738175) (14431708443481403288775052314769305583050609146346213) := rfl
  have hInt19 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14431708443481403288775052314769305583050609146346213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65858222099828091041271205260636682727136914218017561164050072242114447991773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3944155490022004546969 : Int) * (2063059531153798088947300866673290782363794468738175 : Int) * (65858222099828091041271205260636682727136914218017561164050072242114447991773 : Int) = (8137027576042475457226121902782201197313041964903625171063161573950841575 : Int) * 4563439065980806307700121 * 14431708443481403288775052314769305583050609146346213 := rfl
  have hBridge23 : ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH3) = N3.frac (8137027576042475457226121902782201197313041964903625171063161573950841575) (65858222099828091041271205260636682727136914218017561164050072242114447991773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65858222099828091041271205260636682727136914218017561164050072242114447991773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (329291110499140455206356026303183413635684571090087805820250361210572239958865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65858222099828091041271205260636682727136914218017561164050072242114447991773 + (8137027576042475457226121902782201197313041964903625171063161573950841575 : Int) * 5) * (329291110499140455206356026303183413635684571090087805820250361210572239958865 : Int) = (65898907237708303418557335870150593733123479427842079289905388049984202199648 : Int) * 5 * 65858222099828091041271205260636682727136914218017561164050072242114447991773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH3)) = N3.frac (65898907237708303418557335870150593733123479427842079289905388049984202199648) (329291110499140455206356026303183413635684571090087805820250361210572239958865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (329291110499140455206356026303183413635684571090087805820250361210572239958865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (329291110499140455206356026303183413635684571090087805820250361210572239958865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65898907237708303418557335870150593733123479427842079289905388049984202199648 : Int) * 329291110499140455206356026303183413635684571090087805820250361210572239958865 = (65898907237708303418557335870150593733123479427842079289905388049984202199648 : Int) * 329291110499140455206356026303183413635684571090087805820250361210572239958865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH3)) = q11EdgeS003G011082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F01LogY ^ 2) 2 3 q11EdgeS003G011082F01LogH3 q11EdgeS003G011082F01LogH2 q11EdgeS003G011082F01LogH3_exact hBridge32
theorem q11EdgeS003G011082F01LogH1_exact : hsum (q11EdgeS003G011082F01LogY ^ 2) 1 5 = q11EdgeS003G011082F01LogH1 := by
  have hBridge1 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt2 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge6 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge8 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F01LogH1 = N3.frac (501159888114094724834780481560271995129657973967910339043885765346518734306089738861665950072129774467) (1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F01LogH2 = N3.frac (65898907237708303418557335870150593733123479427842079289905388049984202199648) (329291110499140455206356026303183413635684571090087805820250361210572239958865) := rfl
  have hInt19 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (329291110499140455206356026303183413635684571090087805820250361210572239958865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3944155490022004546969 : Int) * (65898907237708303418557335870150593733123479427842079289905388049984202199648 : Int) * (1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665 : Int) = (259915536768058015546406610562523339562632803458129148538442294137974930797923783964530147531266912 : Int) * 4563439065980806307700121 * 329291110499140455206356026303183413635684571090087805820250361210572239958865 := rfl
  have hBridge23 : ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH2) = N3.frac (259915536768058015546406610562523339562632803458129148538442294137974930797923783964530147531266912) (1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665 + (259915536768058015546406610562523339562632803458129148538442294137974930797923783964530147531266912 : Int) * 3) * (1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665 : Int) = (501159888114094724834780481560271995129657973967910339043885765346518734306089738861665950072129774467 : Int) * 3 * 1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH2)) = N3.frac (501159888114094724834780481560271995129657973967910339043885765346518734306089738861665950072129774467) (1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (501159888114094724834780481560271995129657973967910339043885765346518734306089738861665950072129774467 : Int) * 1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665 = (501159888114094724834780481560271995129657973967910339043885765346518734306089738861665950072129774467 : Int) * 1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH2)) = q11EdgeS003G011082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F01LogY ^ 2) 1 4 q11EdgeS003G011082F01LogH2 q11EdgeS003G011082F01LogH1 q11EdgeS003G011082F01LogH2_exact hBridge32
theorem q11EdgeS003G011082F01LogH0_exact : hsum (q11EdgeS003G011082F01LogY ^ 2) 0 6 = q11EdgeS003G011082F01LogH0 := by
  have hBridge1 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt2 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge6 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge8 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F01LogH0 = N3.frac (6859456161548345312031009226324629473276069083648149375965417768986432521428338057239503978645278904237253567702673065757182988) (6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F01LogH1 = N3.frac (501159888114094724834780481560271995129657973967910339043885765346518734306089738861665950072129774467) (1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665) := rfl
  have hInt19 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3944155490022004546969 : Int) * (501159888114094724834780481560271995129657973967910339043885765346518734306089738861665950072129774467 : Int) * (6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465 : Int) = (1976652524084020251634124161494332613355191203369056545700785654678595517177053168013582890804567018948430062390122478440523 : Int) * 4563439065980806307700121 * 1502699917731980000457702224849128415370286023493356629686041969157142278125875445233104259773795522665 := rfl
  have hBridge23 : ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH1) = N3.frac (1976652524084020251634124161494332613355191203369056545700785654678595517177053168013582890804567018948430062390122478440523) (6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465 + (1976652524084020251634124161494332613355191203369056545700785654678595517177053168013582890804567018948430062390122478440523 : Int) * 1) * (6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465 : Int) = (6859456161548345312031009226324629473276069083648149375965417768986432521428338057239503978645278904237253567702673065757182988 : Int) * 1 * 6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH1)) = N3.frac (6859456161548345312031009226324629473276069083648149375965417768986432521428338057239503978645278904237253567702673065757182988) (6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6859456161548345312031009226324629473276069083648149375965417768986432521428338057239503978645278904237253567702673065757182988 : Int) * 6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465 = (6859456161548345312031009226324629473276069083648149375965417768986432521428338057239503978645278904237253567702673065757182988 : Int) * 6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082F01LogY ^ 2) * q11EdgeS003G011082F01LogH1)) = q11EdgeS003G011082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F01LogY ^ 2) 0 5 q11EdgeS003G011082F01LogH1 q11EdgeS003G011082F01LogH0 q11EdgeS003G011082F01LogH1_exact hBridge32
theorem q11EdgeS003G011082F01LogP0_exact : (q11EdgeS003G011082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082F01LogP0 := by
  have hBridge1 : q11EdgeS003G011082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082F01LogP1_exact : (q11EdgeS003G011082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082F01LogP1 := by
  have hBridge1 : q11EdgeS003G011082F01LogP1 = N3.frac (3944155490022004546969) (4563439065980806307700121) := rfl
  have hBridge2 : q11EdgeS003G011082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt4 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge8 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge10 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3944155490022004546969 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 1 * 4563439065980806307700121 := rfl
  have hBridge15 : (q11EdgeS003G011082F01LogP0 * (q11EdgeS003G011082F01LogY ^ 2)) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3944155490022004546969 : Int) * 4563439065980806307700121 = (3944155490022004546969 : Int) * 4563439065980806307700121 := rfl
  have hBridge19 : (q11EdgeS003G011082F01LogP0 * (q11EdgeS003G011082F01LogY ^ 2)) = q11EdgeS003G011082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F01LogY ^ 2) 0 q11EdgeS003G011082F01LogP0 q11EdgeS003G011082F01LogP1 q11EdgeS003G011082F01LogP0_exact hBridge19
theorem q11EdgeS003G011082F01LogP2_exact : (q11EdgeS003G011082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082F01LogP2 := by
  have hBridge1 : q11EdgeS003G011082F01LogP2 = N3.frac (15556362529470718809465972619707310927086961) (20824976108919773865476265966478074434416463414641) := rfl
  have hBridge2 : q11EdgeS003G011082F01LogP1 = N3.frac (3944155490022004546969) (4563439065980806307700121) := rfl
  have hBridge3 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt4 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge8 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge10 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge9.trans hBridge8
  have hInt11 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20824976108919773865476265966478074434416463414641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3944155490022004546969 : Int) * (3944155490022004546969 : Int) * (20824976108919773865476265966478074434416463414641 : Int) = (15556362529470718809465972619707310927086961 : Int) * 4563439065980806307700121 * 4563439065980806307700121 := rfl
  have hBridge15 : (q11EdgeS003G011082F01LogP1 * (q11EdgeS003G011082F01LogY ^ 2)) = N3.frac (15556362529470718809465972619707310927086961) (20824976108919773865476265966478074434416463414641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20824976108919773865476265966478074434416463414641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20824976108919773865476265966478074434416463414641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15556362529470718809465972619707310927086961 : Int) * 20824976108919773865476265966478074434416463414641 = (15556362529470718809465972619707310927086961 : Int) * 20824976108919773865476265966478074434416463414641 := rfl
  have hBridge19 : (q11EdgeS003G011082F01LogP1 * (q11EdgeS003G011082F01LogY ^ 2)) = q11EdgeS003G011082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F01LogY ^ 2) 1 q11EdgeS003G011082F01LogP1 q11EdgeS003G011082F01LogP2 q11EdgeS003G011082F01LogP1_exact hBridge19
theorem q11EdgeS003G011082F01LogP3_exact : (q11EdgeS003G011082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082F01LogP3 := by
  have hBridge1 : q11EdgeS003G011082F01LogP3 = N3.frac (61356712675384533096548009954961358342524644433893661967671971209) (95033509523561458934013283204381937557196124412723753483477737723108871561) := rfl
  have hBridge2 : q11EdgeS003G011082F01LogP2 = N3.frac (15556362529470718809465972619707310927086961) (20824976108919773865476265966478074434416463414641) := rfl
  have hBridge3 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt4 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge8 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge10 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge9.trans hBridge8
  have hInt11 : (20824976108919773865476265966478074434416463414641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (95033509523561458934013283204381937557196124412723753483477737723108871561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15556362529470718809465972619707310927086961 : Int) * (3944155490022004546969 : Int) * (95033509523561458934013283204381937557196124412723753483477737723108871561 : Int) = (61356712675384533096548009954961358342524644433893661967671971209 : Int) * 20824976108919773865476265966478074434416463414641 * 4563439065980806307700121 := rfl
  have hBridge15 : (q11EdgeS003G011082F01LogP2 * (q11EdgeS003G011082F01LogY ^ 2)) = N3.frac (61356712675384533096548009954961358342524644433893661967671971209) (95033509523561458934013283204381937557196124412723753483477737723108871561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (95033509523561458934013283204381937557196124412723753483477737723108871561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (95033509523561458934013283204381937557196124412723753483477737723108871561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61356712675384533096548009954961358342524644433893661967671971209 : Int) * 95033509523561458934013283204381937557196124412723753483477737723108871561 = (61356712675384533096548009954961358342524644433893661967671971209 : Int) * 95033509523561458934013283204381937557196124412723753483477737723108871561 := rfl
  have hBridge19 : (q11EdgeS003G011082F01LogP2 * (q11EdgeS003G011082F01LogY ^ 2)) = q11EdgeS003G011082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F01LogY ^ 2) 2 q11EdgeS003G011082F01LogP2 q11EdgeS003G011082F01LogP3 q11EdgeS003G011082F01LogP2_exact hBridge19
theorem q11EdgeS003G011082F01LogP4_exact : (q11EdgeS003G011082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082F01LogP4 := by
  have hBridge1 : q11EdgeS003G011082F01LogP4 = N3.frac (242000415148320620739765470121094619941343303588467752454483245263418334260053256215521) (433679629937079365211458073549532010207874754254936978264369976668727930195057848552122441493158881) := rfl
  have hBridge2 : q11EdgeS003G011082F01LogP3 = N3.frac (61356712675384533096548009954961358342524644433893661967671971209) (95033509523561458934013283204381937557196124412723753483477737723108871561) := rfl
  have hBridge3 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt4 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge8 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge10 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge9.trans hBridge8
  have hInt11 : (95033509523561458934013283204381937557196124412723753483477737723108871561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (433679629937079365211458073549532010207874754254936978264369976668727930195057848552122441493158881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61356712675384533096548009954961358342524644433893661967671971209 : Int) * (3944155490022004546969 : Int) * (433679629937079365211458073549532010207874754254936978264369976668727930195057848552122441493158881 : Int) = (242000415148320620739765470121094619941343303588467752454483245263418334260053256215521 : Int) * 95033509523561458934013283204381937557196124412723753483477737723108871561 * 4563439065980806307700121 := rfl
  have hBridge15 : (q11EdgeS003G011082F01LogP3 * (q11EdgeS003G011082F01LogY ^ 2)) = N3.frac (242000415148320620739765470121094619941343303588467752454483245263418334260053256215521) (433679629937079365211458073549532010207874754254936978264369976668727930195057848552122441493158881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (433679629937079365211458073549532010207874754254936978264369976668727930195057848552122441493158881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (433679629937079365211458073549532010207874754254936978264369976668727930195057848552122441493158881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (242000415148320620739765470121094619941343303588467752454483245263418334260053256215521 : Int) * 433679629937079365211458073549532010207874754254936978264369976668727930195057848552122441493158881 = (242000415148320620739765470121094619941343303588467752454483245263418334260053256215521 : Int) * 433679629937079365211458073549532010207874754254936978264369976668727930195057848552122441493158881 := rfl
  have hBridge19 : (q11EdgeS003G011082F01LogP3 * (q11EdgeS003G011082F01LogY ^ 2)) = q11EdgeS003G011082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F01LogY ^ 2) 3 q11EdgeS003G011082F01LogP3 q11EdgeS003G011082F01LogP4 q11EdgeS003G011082F01LogP3_exact hBridge19
theorem q11EdgeS003G011082F01LogP5_exact : (q11EdgeS003G011082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082F01LogP5 := by
  have hBridge1 : q11EdgeS003G011082F01LogP5 = N3.frac (954487265994853050072602560491085714864436661505384279280077131824354460843466573708544859097125823031305849) (1979070565374967183774711429195709997305256534616098216282746604136148319166280232055264183478924772645975508698494355924601) := rfl
  have hBridge2 : q11EdgeS003G011082F01LogP4 = N3.frac (242000415148320620739765470121094619941343303588467752454483245263418334260053256215521) (433679629937079365211458073549532010207874754254936978264369976668727930195057848552122441493158881) := rfl
  have hBridge3 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt4 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge8 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge10 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge9.trans hBridge8
  have hInt11 : (433679629937079365211458073549532010207874754254936978264369976668727930195057848552122441493158881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1979070565374967183774711429195709997305256534616098216282746604136148319166280232055264183478924772645975508698494355924601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (242000415148320620739765470121094619941343303588467752454483245263418334260053256215521 : Int) * (3944155490022004546969 : Int) * (1979070565374967183774711429195709997305256534616098216282746604136148319166280232055264183478924772645975508698494355924601 : Int) = (954487265994853050072602560491085714864436661505384279280077131824354460843466573708544859097125823031305849 : Int) * 433679629937079365211458073549532010207874754254936978264369976668727930195057848552122441493158881 * 4563439065980806307700121 := rfl
  have hBridge15 : (q11EdgeS003G011082F01LogP4 * (q11EdgeS003G011082F01LogY ^ 2)) = N3.frac (954487265994853050072602560491085714864436661505384279280077131824354460843466573708544859097125823031305849) (1979070565374967183774711429195709997305256534616098216282746604136148319166280232055264183478924772645975508698494355924601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1979070565374967183774711429195709997305256534616098216282746604136148319166280232055264183478924772645975508698494355924601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1979070565374967183774711429195709997305256534616098216282746604136148319166280232055264183478924772645975508698494355924601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (954487265994853050072602560491085714864436661505384279280077131824354460843466573708544859097125823031305849 : Int) * 1979070565374967183774711429195709997305256534616098216282746604136148319166280232055264183478924772645975508698494355924601 = (954487265994853050072602560491085714864436661505384279280077131824354460843466573708544859097125823031305849 : Int) * 1979070565374967183774711429195709997305256534616098216282746604136148319166280232055264183478924772645975508698494355924601 := rfl
  have hBridge19 : (q11EdgeS003G011082F01LogP4 * (q11EdgeS003G011082F01LogY ^ 2)) = q11EdgeS003G011082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F01LogY ^ 2) 4 q11EdgeS003G011082F01LogP4 q11EdgeS003G011082F01LogP5 q11EdgeS003G011082F01LogP4_exact hBridge19
theorem q11EdgeS003G011082F01LogP6_exact : (q11EdgeS003G011082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082F01LogP6 := by
  have hBridge1 : q11EdgeS003G011082F01LogP6 = N3.frac (3764646190329693029062996428001548310245538223552272507668030249728294033194920529715781597497156433998339598308256161511724921681) (9031367932364846513433964792158836968645523443133505670489291403344515082219150835058398744475294877742986285419118598357028042758315044222794576721) := rfl
  have hBridge2 : q11EdgeS003G011082F01LogP5 = N3.frac (954487265994853050072602560491085714864436661505384279280077131824354460843466573708544859097125823031305849) (1979070565374967183774711429195709997305256534616098216282746604136148319166280232055264183478924772645975508698494355924601) := rfl
  have hBridge3 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hInt4 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge8 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge10 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge9.trans hBridge8
  have hInt11 : (1979070565374967183774711429195709997305256534616098216282746604136148319166280232055264183478924772645975508698494355924601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9031367932364846513433964792158836968645523443133505670489291403344515082219150835058398744475294877742986285419118598357028042758315044222794576721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (954487265994853050072602560491085714864436661505384279280077131824354460843466573708544859097125823031305849 : Int) * (3944155490022004546969 : Int) * (9031367932364846513433964792158836968645523443133505670489291403344515082219150835058398744475294877742986285419118598357028042758315044222794576721 : Int) = (3764646190329693029062996428001548310245538223552272507668030249728294033194920529715781597497156433998339598308256161511724921681 : Int) * 1979070565374967183774711429195709997305256534616098216282746604136148319166280232055264183478924772645975508698494355924601 * 4563439065980806307700121 := rfl
  have hBridge15 : (q11EdgeS003G011082F01LogP5 * (q11EdgeS003G011082F01LogY ^ 2)) = N3.frac (3764646190329693029062996428001548310245538223552272507668030249728294033194920529715781597497156433998339598308256161511724921681) (9031367932364846513433964792158836968645523443133505670489291403344515082219150835058398744475294877742986285419118598357028042758315044222794576721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9031367932364846513433964792158836968645523443133505670489291403344515082219150835058398744475294877742986285419118598357028042758315044222794576721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9031367932364846513433964792158836968645523443133505670489291403344515082219150835058398744475294877742986285419118598357028042758315044222794576721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3764646190329693029062996428001548310245538223552272507668030249728294033194920529715781597497156433998339598308256161511724921681 : Int) * 9031367932364846513433964792158836968645523443133505670489291403344515082219150835058398744475294877742986285419118598357028042758315044222794576721 = (3764646190329693029062996428001548310245538223552272507668030249728294033194920529715781597497156433998339598308256161511724921681 : Int) * 9031367932364846513433964792158836968645523443133505670489291403344515082219150835058398744475294877742986285419118598357028042758315044222794576721 := rfl
  have hBridge19 : (q11EdgeS003G011082F01LogP5 * (q11EdgeS003G011082F01LogY ^ 2)) = q11EdgeS003G011082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F01LogY ^ 2) 5 q11EdgeS003G011082F01LogP5 q11EdgeS003G011082F01LogP6 q11EdgeS003G011082F01LogP5_exact hBridge19
def q11EdgeS003G011082F01LogPositive : QI := ⟨((1491913034259 : Rat) / 549755813888), ((372978258565 : Rat) / 137438953472)⟩
theorem q11EdgeS003G011082F01LogPositive_exact : logPos q11EdgeS003G011082F01LogArgument q11EdgeS003G011082F01LogK = q11EdgeS003G011082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082F01LogArgument q11EdgeS003G011082F01LogK q11EdgeS003G011082F01LogDown q11EdgeS003G011082F01LogUp q11EdgeS003G011082F01LogY q11EdgeS003G011082F01LogH0 q11EdgeS003G011082F01LogP6 q11EdgeS003G011082F01LogPositive
    q11EdgeS003G011082F01LogDown_exact q11EdgeS003G011082F01LogUp_exact q11EdgeS003G011082F01LogY_exact q11EdgeS003G011082F01LogH0_exact q11EdgeS003G011082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F01LogDown = N3.frac (1036709115963) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082F01LogUp = N3.frac (259177278991) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G011082F01LogY = N3.frac (-62802511813) (2136220743739) := rfl
  have hBridge7 : q11EdgeS003G011082F01LogH0 = N3.frac (6859456161548345312031009226324629473276069083648149375965417768986432521428338057239503978645278904237253567702673065757182988) (6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465) := rfl
  have hBridge8 : q11EdgeS003G011082F01LogP6 = N3.frac (3764646190329693029062996428001548310245538223552272507668030249728294033194920529715781597497156433998339598308256161511724921681) (9031367932364846513433964792158836968645523443133505670489291403344515082219150835058398744475294877742986285419118598357028042758315044222794576721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1036709115963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1036709115962 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2136220743739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2136220743738 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-62802511813 : Int) * 1 < (0 : Int) * 2136220743739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62802511812 rfl
  have hBridge16 : q11EdgeS003G011082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G011082F01LogY) = N3.frac (62802511813) (2136220743739) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-62802511813) (2136220743739))
  have hInt18 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-62802511813 : Int) * (6859456161548345312031009226324629473276069083648149375965417768986432521428338057239503978645278904237253567702673065757182988 : Int) * (14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635 : Int) = (-430791076616395592829430627958564533068268296436016986319656727716250533463730576472741418789130628120039812940323520483892410393472637244 : Int) * 2136220743739 * 6857479509024261291779375102163135140662713892444780319419716983331753925911161004071490395754474337218305137640282943278742465 := rfl
  have hBridge22 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogH0) = N3.frac (-430791076616395592829430627958564533068268296436016986319656727716250533463730576472741418789130628120039812940323520483892410393472637244) (14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-430791076616395592829430627958564533068268296436016986319656727716250533463730576472741418789130628120039812940323520483892410393472637244 : Int) * (14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635 : Int) = (-861582153232791185658861255917129066136536592872033972639313455432501066927461152945482837578261256240079625880647040967784820786945274488 : Int) * 1 * 14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogH0)) = N3.frac (-861582153232791185658861255917129066136536592872033972639313455432501066927461152945482837578261256240079625880647040967784820786945274488) (14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9031367932364846513433964792158836968645523443133505670489291403344515082219150835058398744475294877742986285419118598357028042758315044222794576721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19292995521456987068026485323169091264581188313143617556083007945687719040984497131457475481421438241043459240328906463512097668958847256796090905899950315899819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62802511813 : Int) * (3764646190329693029062996428001548310245538223552272507668030249728294033194920529715781597497156433998339598308256161511724921681 : Int) * (19292995521456987068026485323169091264581188313143617556083007945687719040984497131457475481421438241043459240328906463512097668958847256796090905899950315899819 : Int) = (236429236839945992822392585490744041736485603215184628985816602841002526060061410699071591309343178180089677445139932398770140331877502317653 : Int) * 2136220743739 * 9031367932364846513433964792158836968645523443133505670489291403344515082219150835058398744475294877742986285419118598357028042758315044222794576721 := rfl
  have hBridge32 : ((-q11EdgeS003G011082F01LogY) * q11EdgeS003G011082F01LogP6) = N3.frac (236429236839945992822392585490744041736485603215184628985816602841002526060061410699071591309343178180089677445139932398770140331877502317653) (19292995521456987068026485323169091264581188313143617556083007945687719040984497131457475481421438241043459240328906463512097668958847256796090905899950315899819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2136220743739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-62802511813 : Int) * (-62802511813 : Int) * (4563439065980806307700121 : Int) = (3944155490022004546969 : Int) * 2136220743739 * 2136220743739 := rfl
  have hBridge37 : (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) = N3.frac (3944155490022004546969) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G011082F01LogY ^ 2) = (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogY) := pow_two q11EdgeS003G011082F01LogY
  have hBridge39 : (q11EdgeS003G011082F01LogY ^ 2) = N3.frac (3944155490022004546969) (4563439065980806307700121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4563439065980806307700121 - (3944155490022004546969 : Int) * 1) * (4563439065980806307700121 : Int) = (4559494910490784303153152 : Int) * 1 * 4563439065980806307700121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G011082F01LogY ^ 2)) = N3.frac (4559494910490784303153152) (4563439065980806307700121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19292995521456987068026485323169091264581188313143617556083007945687719040984497131457475481421438241043459240328906463512097668958847256796090905899950315899819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4563439065980806307700121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (19276320690675923545102148645558839019878745246487168435115453240548451485489694896057409414316834783881847145365929781074996627922396829271765444579333534384128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4559494910490784303153152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (236429236839945992822392585490744041736485603215184628985816602841002526060061410699071591309343178180089677445139932398770140331877502317653 : Int) * 4563439065980806307700121 * (19276320690675923545102148645558839019878745246487168435115453240548451485489694896057409414316834783881847145365929781074996627922396829271765444579333534384128 : Int) = (236429236839945992822392585490744041736485603215184628985816602841002526060061410699071591309343178180089677445139932398770140331877502317653 : Int) * 19292995521456987068026485323169091264581188313143617556083007945687719040984497131457475481421438241043459240328906463512097668958847256796090905899950315899819 * (4559494910490784303153152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G011082F01LogY) * q11EdgeS003G011082F01LogP6) / ((1 : Rat) - (q11EdgeS003G011082F01LogY ^ 2))) = N3.frac (236429236839945992822392585490744041736485603215184628985816602841002526060061410699071591309343178180089677445139932398770140331877502317653) (19276320690675923545102148645558839019878745246487168435115453240548451485489694896057409414316834783881847145365929781074996627922396829271765444579333534384128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19276320690675923545102148645558839019878745246487168435115453240548451485489694896057409414316834783881847145365929781074996627922396829271765444579333534384128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9638160345337961772551074322779419509939372623243584217557726620274225742744847448028704707158417391940923572682964890537498313961198414635882722289666767192064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (236429236839945992822392585490744041736485603215184628985816602841002526060061410699071591309343178180089677445139932398770140331877502317653 : Int) * (9638160345337961772551074322779419509939372623243584217557726620274225742744847448028704707158417391940923572682964890537498313961198414635882722289666767192064 : Int) = (236429236839945992822392585490744041736485603215184628985816602841002526060061410699071591309343178180089677445139932398770140331877502317653 : Int) * 1 * 19276320690675923545102148645558839019878745246487168435115453240548451485489694896057409414316834783881847145365929781074996627922396829271765444579333534384128 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G011082F01LogY) * q11EdgeS003G011082F01LogP6) / ((1 : Rat) - (q11EdgeS003G011082F01LogY ^ 2)))) = N3.frac (236429236839945992822392585490744041736485603215184628985816602841002526060061410699071591309343178180089677445139932398770140331877502317653) (9638160345337961772551074322779419509939372623243584217557726620274225742744847448028704707158417391940923572682964890537498313961198414635882722289666767192064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G011082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G011082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G011082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G011082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((259177278991 : Int) * 1099511627776 - (1036709115963 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G011082F01LogUp - q11EdgeS003G011082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1036709115963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1036709115963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1036709115963 : Int) = (1 : Int) * 1099511627776 * (1036709115963 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G011082F01LogUp - q11EdgeS003G011082F01LogDown) / q11EdgeS003G011082F01LogDown) = N3.frac (1) (1036709115963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9638160345337961772551074322779419509939372623243584217557726620274225742744847448028704707158417391940923572682964890537498313961198414635882722289666767192064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-861582153232791185658861255917129066136536592872033972639313455432501066927461152945482837578261256240079625880647040967784820786945274488 : Int) * 9638160345337961772551074322779419509939372623243584217557726620274225742744847448028704707158417391940923572682964890537498313961198414635882722289666767192064 - (236429236839945992822392585490744041736485603215184628985816602841002526060061410699071591309343178180089677445139932398770140331877502317653 : Int) * 14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635) * (11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920 : Int) = (-654729907105767075737740858796869890341131885205119759022252168324312368949609209628492797989444037092771777684623403892535437183569746557044159581968349267286911 : Int) * 14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635 * 9638160345337961772551074322779419509939372623243584217557726620274225742744847448028704707158417391940923572682964890537498313961198414635882722289666767192064 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082F01LogY) * q11EdgeS003G011082F01LogP6) / ((1 : Rat) - (q11EdgeS003G011082F01LogY ^ 2))))) = N3.frac (-654729907105767075737740858796869890341131885205119759022252168324312368949609209628492797989444037092771777684623403892535437183569746557044159581968349267286911) (11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G011082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1061637420546087822656296810418150857351300752625116326454083847657845567023305778739276307751462181824852631230242199761467986357229630365795568870979796992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-654729907105767075737740858796869890341131885205119759022252168324312368949609209628492797989444037092771777684623403892535437183569746557044159581968349267286911 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920) * (1061637420546087822656296810418150857351300752625116326454083847657845567023305778739276307751462181824852631230242199761467986357229630365795568870979796992000000000000000000000 : Int) = (2881044029654832914934465761060205841812641992922152837973992312887242947909947476206647153075917016444580709386010744794292720428997987877539023017052705182092034563213825135281 : Int) * 11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082F01LogY) * q11EdgeS003G011082F01LogP6) / ((1 : Rat) - (q11EdgeS003G011082F01LogY ^ 2))))) + ((q11EdgeS003G011082F01LogK : Rat) * L2.lo)) = N3.frac (2881044029654832914934465761060205841812641992922152837973992312887242947909947476206647153075917016444580709386010744794292720428997987877539023017052705182092034563213825135281) (1061637420546087822656296810418150857351300752625116326454083847657845567023305778739276307751462181824852631230242199761467986357229630365795568870979796992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9638160345337961772551074322779419509939372623243584217557726620274225742744847448028704707158417391940923572682964890537498313961198414635882722289666767192064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-861582153232791185658861255917129066136536592872033972639313455432501066927461152945482837578261256240079625880647040967784820786945274488 : Int) * 9638160345337961772551074322779419509939372623243584217557726620274225742744847448028704707158417391940923572682964890537498313961198414635882722289666767192064 + (236429236839945992822392585490744041736485603215184628985816602841002526060061410699071591309343178180089677445139932398770140331877502317653 : Int) * 14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635) * (11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920 : Int) = (-654729907105767075191589321696594646921405012721501022610970424897235875992372857065776962790702178377916401760040662296528282285296502715885135415331318913508481 : Int) * 14649089976942760018920005567443591657894469052664556266939257799033848837785273463358573220344818616689476889534969992537311179770942176635 * 9638160345337961772551074322779419509939372623243584217557726620274225742744847448028704707158417391940923572682964890537498313961198414635882722289666767192064 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F01LogY) * q11EdgeS003G011082F01LogP6) / ((1 : Rat) - (q11EdgeS003G011082F01LogY ^ 2))))) = N3.frac (-654729907105767075191589321696594646921405012721501022610970424897235875992372857065776962790702178377916401760040662296528282285296502715885135415331318913508481) (11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1036709115963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-654729907105767075191589321696594646921405012721501022610970424897235875992372857065776962790702178377916401760040662296528282285296502715885135415331318913508481 : Int) * 1036709115963 + (1 : Int) * 11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920) * (11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920 : Int) = (-654729907095029178680932374779007401668744422044946754485022116276460459115084183588606554923729723755605592535211518739766596821183160324095674351693238004032641 : Int) * 11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920 * 1036709115963 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F01LogY) * q11EdgeS003G011082F01LogP6) / ((1 : Rat) - (q11EdgeS003G011082F01LogY ^ 2))))) + ((q11EdgeS003G011082F01LogUp - q11EdgeS003G011082F01LogDown) / q11EdgeS003G011082F01LogDown)) = N3.frac (-654729907095029178680932374779007401668744422044946754485022116276460459115084183588606554923729723755605592535211518739766596821183160324095674351693238004032641) (11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G011082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1061637420546087822656296810418150857351300752625116326454083847657845567023305778739276307751462181824852631230242199761467986357229630365795568870979796992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-654729907095029178680932374779007401668744422044946754485022116276460459115084183588606554923729723755605592535211518739766596821183160324095674351693238004032641 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920) * (1061637420546087822656296810418150857351300752625116326454083847657845567023305778739276307751462181824852631230242199761467986357229630365795568870979796992000000000000000000000 : Int) = (2881044029655856960602241562224196231833162529967766500948650320849206341018281228173653184684231102266405622496408443530820726722121412791635066359717027838615934421400381041999 : Int) * 11132075198865345847296490842810229533979975379846339771279174246416730732870298802473153936767972087691766726448824448570810552625184168904444544244565116106833920 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F01LogY) * q11EdgeS003G011082F01LogP6) / ((1 : Rat) - (q11EdgeS003G011082F01LogY ^ 2))))) + ((q11EdgeS003G011082F01LogUp - q11EdgeS003G011082F01LogDown) / q11EdgeS003G011082F01LogDown)) + ((q11EdgeS003G011082F01LogK : Rat) * L2.hi)) = N3.frac (2881044029655856960602241562224196231833162529967766500948650320849206341018281228173653184684231102266405622496408443530820726722121412791635066359717027838615934421400381041999) (1061637420546087822656296810418150857351300752625116326454083847657845567023305778739276307751462181824852631230242199761467986357229630365795568870979796992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1061637420546087822656296810418150857351300752625116326454083847657845567023305778739276307751462181824852631230242199761467986357229630365795568870979796992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2983826068518 : Int) * 1061637420546087822656296810418150857351300752625116326454083847657845567023305778739276307751462181824852631230242199761467986357229630365795568870979796992000000000000000000000 ≤ (2881044029654832914934465761060205841812641992922152837973992312887242947909947476206647153075917016444580709386010744794292720428997987877539023017052705182092034563213825135281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487929222804469901351344351079596554153621465138627093527815312098176771268425119229313394469794362360226952601888196904318403351504060839398839501121109786886044440235717165056 rfl
  have hInt115 : (2881044029654832914934465761060205841812641992922152837973992312887242947909947476206647153075917016444580709386010744794292720428997987877539023017052705182092034563213825135281 : Int) * 1099511627776 < ((2983826068518 : Int)+1) * 1061637420546087822656296810418150857351300752625116326454083847657845567023305778739276307751462181824852631230242199761467986357229630365795568870979796992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573708197741617921304952459338554303197679287486489232926268535559668795754880659509962913281667819464625678628354002857149583005725569526396729369858687205113955559764282834943 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082F01LogY) * q11EdgeS003G011082F01LogP6) / ((1 : Rat) - (q11EdgeS003G011082F01LogY ^ 2))))) + ((q11EdgeS003G011082F01LogK : Rat) * L2.lo))) = N3.frac (2983826068518) 1099511627776 := root129_rdn_cert (2983826068518 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1061637420546087822656296810418150857351300752625116326454083847657845567023305778739276307751462181824852631230242199761467986357229630365795568870979796992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2983826068520 : Int)-1) * 1061637420546087822656296810418150857351300752625116326454083847657845567023305778739276307751462181824852631230242199761467986357229630365795568870979796992000000000000000000000 < (2881044029655856960602241562224196231833162529967766500948650320849206341018281228173653184684231102266405622496408443530820726722121412791635066359717027838615934421400381041999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 552241921351514125936636787745087426662709250605599338245670113908555140569362999357564843742405101418511249896012747106959139568128013767500823465210991717201688914971510964223 rfl
  have hInt119 : (2881044029655856960602241562224196231833162529967766500948650320849206341018281228173653184684231102266405622496408443530820726722121412791635066359717027838615934421400381041999 : Int) * 1099511627776 ≤ (2983826068520 : Int) * 1061637420546087822656296810418150857351300752625116326454083847657845567023305778739276307751462181824852631230242199761467986357229630365795568870979796992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 509395499194573696719660022673063430688591502019516988208413733749290426453942779381711464009057080406341381334229452654508846789101616598294745405768805274798311085028489035776 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F01LogY) * q11EdgeS003G011082F01LogP6) / ((1 : Rat) - (q11EdgeS003G011082F01LogY ^ 2))))) + ((q11EdgeS003G011082F01LogUp - q11EdgeS003G011082F01LogDown) / q11EdgeS003G011082F01LogDown)) + ((q11EdgeS003G011082F01LogK : Rat) * L2.hi))) = N3.frac (2983826068520) 1099511627776 := root129_rup_cert (2983826068520 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G011082F01LogPositive.lo = N3.frac (1491913034259) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G011082F01LogPositive.hi = N3.frac (372978258565) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2983826068518 : Int) * 549755813888 = (1491913034259 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082F01LogY) * q11EdgeS003G011082F01LogP6) / ((1 : Rat) - (q11EdgeS003G011082F01LogY ^ 2))))) + ((q11EdgeS003G011082F01LogK : Rat) * L2.lo))) = q11EdgeS003G011082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2983826068520 : Int) * 137438953472 = (372978258565 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G011082F01LogY * q11EdgeS003G011082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F01LogY) * q11EdgeS003G011082F01LogP6) / ((1 : Rat) - (q11EdgeS003G011082F01LogY ^ 2))))) + ((q11EdgeS003G011082F01LogUp - q11EdgeS003G011082F01LogDown) / q11EdgeS003G011082F01LogDown)) + ((q11EdgeS003G011082F01LogK : Rat) * L2.hi))) = q11EdgeS003G011082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G011082F01LogValue : QI := ⟨((1491913034259 : Rat) / 549755813888), ((372978258565 : Rat) / 137438953472)⟩
theorem q11EdgeS003G011082F01LogValue_exact : logI q11EdgeS003G011082F01LogArgument = q11EdgeS003G011082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082F01LogArgument q11EdgeS003G011082F01LogK q11EdgeS003G011082F01LogPositive q11EdgeS003G011082F01LogValue q11EdgeS003G011082F01LogK_exact q11EdgeS003G011082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F01LogArgument = N3.frac (5893329927219711127316559201575352119321) (390646269618942091866053022258025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt7 : (0 : Int) * 390646269618942091866053022258025000000 < (5893329927219711127316559201575352119321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5893329927219711127316559201575352119320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082F01LogPositive.lo = N3.frac (1491913034259) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G011082F01LogPositive.hi = N3.frac (372978258565) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G011082F01LogValue.lo = N3.frac (1491913034259) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G011082F01LogValue.hi = N3.frac (372978258565) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1491913034259 : Int) * 549755813888 = (1491913034259 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G011082F01LogPositive.lo = q11EdgeS003G011082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (372978258565 : Int) * 137438953472 = (372978258565 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G011082F01LogPositive.hi = q11EdgeS003G011082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082F01AtanMagnitude : Rat := ((76612084955853049861 : Rat) / 4890640646875000000)
def q11EdgeS003G011082F01AtanReduced : Rat := ((4890640646875000000 : Rat) / 76612084955853049861)
def q11EdgeS003G011082F01AtanRatio : Rat := ((4890640646875000000 : Rat) / 76612084955853049861)
def q11EdgeS003G011082F01AtanDown : Rat := ((70188877663 : Rat) / 1099511627776)
def q11EdgeS003G011082F01AtanUp : Rat := ((2193402427 : Rat) / 34359738368)
def q11EdgeS003G011082F01AtanIndex : Nat := 0
theorem q11EdgeS003G011082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082F01AtanArgument = q11EdgeS003G011082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082F01AtanArgument = N3.frac (76612084955853049861) (4890640646875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (0 : Int) * 4890640646875000000 ≤ (76612084955853049861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76612084955853049861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082F01AtanMagnitude = N3.frac (76612084955853049861) (4890640646875000000) := rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (76612084955853049861 : Int) * 4890640646875000000 = (76612084955853049861 : Int) * 4890640646875000000 := rfl
  have hBridge11 : q11EdgeS003G011082F01AtanArgument = q11EdgeS003G011082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082F01AtanMagnitude = q11EdgeS003G011082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G011082F01AtanMagnitude = N3.frac (76612084955853049861) (4890640646875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (1 : Int) * 4890640646875000000 < (76612084955853049861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71721444308978049860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76612084955853049861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (76612084955853049861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4890640646875000000 * (76612084955853049861 : Int) = (4890640646875000000 : Int) * 1 * (76612084955853049861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082F01AtanMagnitude) = N3.frac (4890640646875000000) (76612084955853049861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082F01AtanReduced = N3.frac (4890640646875000000) (76612084955853049861) := rfl
  have hInt14 : (76612084955853049861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (76612084955853049861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4890640646875000000 : Int) * 76612084955853049861 = (4890640646875000000 : Int) * 76612084955853049861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082F01AtanMagnitude) = q11EdgeS003G011082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082F01AtanIndex_exact : atIdx q11EdgeS003G011082F01AtanReduced = q11EdgeS003G011082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G011082F01AtanReduced = N3.frac (4890640646875000000) (76612084955853049861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (76612084955853049861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76612084955853049860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4890640646875000000 : Int) * 8 < (1 : Int) * 76612084955853049861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37486959780853049860 rfl
  have hBridge13 : q11EdgeS003G011082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G011082F01AtanIndex]
theorem q11EdgeS003G011082F01AtanRatio_exact : (q11EdgeS003G011082F01AtanReduced - (q11EdgeS003G011082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082F01AtanReduced * ((q11EdgeS003G011082F01AtanIndex : Rat) / 4)) = q11EdgeS003G011082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G011082F01AtanReduced = N3.frac (4890640646875000000) (76612084955853049861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G011082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G011082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G011082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (76612084955853049861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76612084955853049861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4890640646875000000 : Int) * 1 - (0 : Int) * 76612084955853049861) * (76612084955853049861 : Int) = (4890640646875000000 : Int) * 76612084955853049861 * 1 := rfl
  have hBridge16 : (q11EdgeS003G011082F01AtanReduced - ((q11EdgeS003G011082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (4890640646875000000) (76612084955853049861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (76612084955853049861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4890640646875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 76612084955853049861 * 1 := rfl
  have hBridge22 : (q11EdgeS003G011082F01AtanReduced * ((q11EdgeS003G011082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082F01AtanReduced * ((q11EdgeS003G011082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (76612084955853049861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76612084955853049861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4890640646875000000 : Int) * 1 * (76612084955853049861 : Int) = (4890640646875000000 : Int) * 76612084955853049861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082F01AtanReduced - ((q11EdgeS003G011082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082F01AtanReduced * ((q11EdgeS003G011082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4890640646875000000) (76612084955853049861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082F01AtanRatio = N3.frac (4890640646875000000) (76612084955853049861) := rfl
  have hInt35 : (76612084955853049861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (76612084955853049861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4890640646875000000 : Int) * 76612084955853049861 = (4890640646875000000 : Int) * 76612084955853049861 := rfl
  have hBridge38 : ((q11EdgeS003G011082F01AtanReduced - ((q11EdgeS003G011082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082F01AtanReduced * ((q11EdgeS003G011082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082F01AtanDown_exact : rdn q11EdgeS003G011082F01AtanRatio = q11EdgeS003G011082F01AtanDown := by
  have hBridge1 : q11EdgeS003G011082F01AtanRatio = N3.frac (4890640646875000000) (76612084955853049861) := rfl
  have hInt2 : 0 < (76612084955853049861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70188877663 : Int) * 76612084955853049861 ≤ (4890640646875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39268385100831845157 rfl
  have hInt4 : (4890640646875000000 : Int) * 1099511627776 < ((70188877663 : Int)+1) * 76612084955853049861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37343699855021204703 rfl
  have hBridge5 : (rdn q11EdgeS003G011082F01AtanRatio) = N3.frac (70188877663) 1099511627776 := root129_rdn_cert (70188877663 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70188877663 : Int) * 1099511627776 = (70188877663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082F01AtanRatio) = q11EdgeS003G011082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082F01AtanUp_exact : rup q11EdgeS003G011082F01AtanRatio = q11EdgeS003G011082F01AtanUp := by
  have hBridge1 : q11EdgeS003G011082F01AtanRatio = N3.frac (4890640646875000000) (76612084955853049861) := rfl
  have hInt2 : 0 < (76612084955853049861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70188877664 : Int)-1) * 76612084955853049861 < (4890640646875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39268385100831845156 rfl
  have hInt4 : (4890640646875000000 : Int) * 1099511627776 ≤ (70188877664 : Int) * 76612084955853049861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37343699855021204704 rfl
  have hBridge5 : (rup q11EdgeS003G011082F01AtanRatio) = N3.frac (70188877664) 1099511627776 := root129_rup_cert (70188877664 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082F01AtanUp = N3.frac (2193402427) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70188877664 : Int) * 34359738368 = (2193402427 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082F01AtanRatio) = q11EdgeS003G011082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082F01AtanH0 : Rat := ((8935371515445091208531405936418009994898291054548021937388510752357875839485736572081212854238555981182192092169091782353413 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G011082F01AtanH1 : Rat := ((2461050425556871013201740429988599104369871361645979900597910416480039589444545782473301401781581883 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G011082F01AtanH2 : Rat := ((1220872246509731516731458385965667619466705167755764944399476278415117467013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G011082F01AtanH3 : Rat := ((144231598589855821327811133633951629748960387884479 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G011082F01AtanH4 : Rat := ((13253845708832596698693815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G011082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082F01AtanP1 : Rat := ((4926478547591580341569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G011082F01AtanP2 : Rat := ((24270190879880046932483188941016894709381761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G011082F01AtanP3 : Rat := ((119566574715681872956895854570133535745404183165957038161198723009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G011082F01AtanP4 : Rat := ((589042165345812606709465324717576884435551108953353766924084141155815296163150839461121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G011082F01AtanP5 : Rat := ((2901903591203038408610148380942583112936626374133159121254520454552086351559667245885125315830866045075638849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G011082F01AtanP6 : Rat := ((14296165789240735758919117290596637114404553650849624865257995005364319003339421062068894860052064995571462519897202983732306014081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G011082F01AtanH6_exact : hsum (-q11EdgeS003G011082F01AtanDown ^ 2) 6 0 = q11EdgeS003G011082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70188877663 : Int) * (70188877663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01AtanDown ^ 2) = (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) := pow_two q11EdgeS003G011082F01AtanDown
  have hBridge8 : (q11EdgeS003G011082F01AtanDown ^ 2) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F01AtanDown ^ 2)) = N3.frac (-4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082F01AtanH5_exact : hsum (-q11EdgeS003G011082F01AtanDown ^ 2) 5 1 = q11EdgeS003G011082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70188877663 : Int) * (70188877663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01AtanDown ^ 2) = (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) := pow_two q11EdgeS003G011082F01AtanDown
  have hBridge8 : (q11EdgeS003G011082F01AtanDown ^ 2) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F01AtanDown ^ 2)) = N3.frac (-4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4926478547591580341569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH6)) = q11EdgeS003G011082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F01AtanDown ^ 2) 5 0 q11EdgeS003G011082F01AtanH6 q11EdgeS003G011082F01AtanH5 q11EdgeS003G011082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_baac1b26c056ea1e : q11EdgeS003G011082F01AtanH4 = N3.frac (13253845708832596698693815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanH4_exact : hsum (-q11EdgeS003G011082F01AtanDown ^ 2) 4 2 = q11EdgeS003G011082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70188877663 : Int) * (70188877663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01AtanDown ^ 2) = (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) := pow_two q11EdgeS003G011082F01AtanDown
  have hBridge8 : (q11EdgeS003G011082F01AtanDown ^ 2) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F01AtanDown ^ 2)) = N3.frac (-4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F01AtanH4 = N3.frac (13253845708832596698693815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_baac1b26c056ea1e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4926478547591580341569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4926478547591580341569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH5) = N3.frac (-4926478547591580341569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4926478547591580341569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13253845708832596698693815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH5)) = N3.frac (13253845708832596698693815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13253845708832596698693815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13253845708832596698693815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH5)) = q11EdgeS003G011082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F01AtanDown ^ 2) 4 1 q11EdgeS003G011082F01AtanH5 q11EdgeS003G011082F01AtanH4 q11EdgeS003G011082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_91ef47584002b7d1 : q11EdgeS003G011082F01AtanH3 = N3.frac (144231598589855821327811133633951629748960387884479) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanH3_exact : hsum (-q11EdgeS003G011082F01AtanDown ^ 2) 3 3 = q11EdgeS003G011082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70188877663 : Int) * (70188877663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01AtanDown ^ 2) = (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) := pow_two q11EdgeS003G011082F01AtanDown
  have hBridge8 : (q11EdgeS003G011082F01AtanDown ^ 2) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F01AtanDown ^ 2)) = N3.frac (-4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F01AtanH3 = N3.frac (144231598589855821327811133633951629748960387884479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91ef47584002b7d1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F01AtanH4 = N3.frac (13253845708832596698693815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_baac1b26c056ea1e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4926478547591580341569 : Int) * (13253845708832596698693815 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-65294786557652510621952114994341313853847695735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH4) = N3.frac (-65294786557652510621952114994341313853847695735) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-65294786557652510621952114994341313853847695735 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144231598589855821327811133633951629748960387884479 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH4)) = N3.frac (144231598589855821327811133633951629748960387884479) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144231598589855821327811133633951629748960387884479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144231598589855821327811133633951629748960387884479 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH4)) = q11EdgeS003G011082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F01AtanDown ^ 2) 3 2 q11EdgeS003G011082F01AtanH4 q11EdgeS003G011082F01AtanH3 q11EdgeS003G011082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_500096a7ffabf898 : q11EdgeS003G011082F01AtanH2 = N3.frac (1220872246509731516731458385965667619466705167755764944399476278415117467013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanH2_exact : hsum (-q11EdgeS003G011082F01AtanDown ^ 2) 2 4 = q11EdgeS003G011082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70188877663 : Int) * (70188877663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01AtanDown ^ 2) = (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) := pow_two q11EdgeS003G011082F01AtanDown
  have hBridge8 : (q11EdgeS003G011082F01AtanDown ^ 2) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F01AtanDown ^ 2)) = N3.frac (-4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F01AtanH2 = N3.frac (1220872246509731516731458385965667619466705167755764944399476278415117467013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_500096a7ffabf898
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F01AtanH3 = N3.frac (144231598589855821327811133633951629748960387884479) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91ef47584002b7d1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4926478547591580341569 : Int) * (144231598589855821327811133633951629748960387884479 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-710553876337764733953356409834982400348234555807798715759363816133607551 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH3) = N3.frac (-710553876337764733953356409834982400348234555807798715759363816133607551) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-710553876337764733953356409834982400348234555807798715759363816133607551 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220872246509731516731458385965667619466705167755764944399476278415117467013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH3)) = N3.frac (1220872246509731516731458385965667619466705167755764944399476278415117467013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220872246509731516731458385965667619466705167755764944399476278415117467013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220872246509731516731458385965667619466705167755764944399476278415117467013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH3)) = q11EdgeS003G011082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F01AtanDown ^ 2) 2 3 q11EdgeS003G011082F01AtanH3 q11EdgeS003G011082F01AtanH2 q11EdgeS003G011082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1c169b965fa7eccf : q11EdgeS003G011082F01AtanH1 = N3.frac (2461050425556871013201740429988599104369871361645979900597910416480039589444545782473301401781581883) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanH1_exact : hsum (-q11EdgeS003G011082F01AtanDown ^ 2) 1 5 = q11EdgeS003G011082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70188877663 : Int) * (70188877663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01AtanDown ^ 2) = (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) := pow_two q11EdgeS003G011082F01AtanDown
  have hBridge8 : (q11EdgeS003G011082F01AtanDown ^ 2) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F01AtanDown ^ 2)) = N3.frac (-4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F01AtanH1 = N3.frac (2461050425556871013201740429988599104369871361645979900597910416480039589444545782473301401781581883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c169b965fa7eccf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F01AtanH2 = N3.frac (1220872246509731516731458385965667619466705167755764944399476278415117467013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_500096a7ffabf898
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4926478547591580341569 : Int) * (1220872246509731516731458385965667619466705167755764944399476278415117467013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6014600931780131964509640637233587996252361675954048690922640554624193832094052803219808630163397 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH2) = N3.frac (-6014600931780131964509640637233587996252361675954048690922640554624193832094052803219808630163397) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6014600931780131964509640637233587996252361675954048690922640554624193832094052803219808630163397 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461050425556871013201740429988599104369871361645979900597910416480039589444545782473301401781581883 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH2)) = N3.frac (2461050425556871013201740429988599104369871361645979900597910416480039589444545782473301401781581883) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461050425556871013201740429988599104369871361645979900597910416480039589444545782473301401781581883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461050425556871013201740429988599104369871361645979900597910416480039589444545782473301401781581883 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH2)) = q11EdgeS003G011082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F01AtanDown ^ 2) 1 4 q11EdgeS003G011082F01AtanH2 q11EdgeS003G011082F01AtanH1 q11EdgeS003G011082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1bc7fa4d67fd2319 : q11EdgeS003G011082F01AtanH0 = N3.frac (8935371515445091208531405936418009994898291054548021937388510752357875839485736572081212854238555981182192092169091782353413) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanH0_exact : hsum (-q11EdgeS003G011082F01AtanDown ^ 2) 0 6 = q11EdgeS003G011082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70188877663 : Int) * (70188877663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F01AtanDown ^ 2) = (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) := pow_two q11EdgeS003G011082F01AtanDown
  have hBridge8 : (q11EdgeS003G011082F01AtanDown ^ 2) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F01AtanDown ^ 2)) = N3.frac (-4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F01AtanH0 = N3.frac (8935371515445091208531405936418009994898291054548021937388510752357875839485736572081212854238555981182192092169091782353413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bc7fa4d67fd2319
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F01AtanH1 = N3.frac (2461050425556871013201740429988599104369871361645979900597910416480039589444545782473301401781581883) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c169b965fa7eccf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4926478547591580341569 : Int) * (2461050425556871013201740429988599104369871361645979900597910416480039589444545782473301401781581883 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-12124312126047054626353994572426149654139517605237534569723918055468170802618167310508294877121604743212398716478282194427 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH1) = N3.frac (-12124312126047054626353994572426149654139517605237534569723918055468170802618167310508294877121604743212398716478282194427) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-12124312126047054626353994572426149654139517605237534569723918055468170802618167310508294877121604743212398716478282194427 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935371515445091208531405936418009994898291054548021937388510752357875839485736572081212854238555981182192092169091782353413 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH1)) = N3.frac (8935371515445091208531405936418009994898291054548021937388510752357875839485736572081212854238555981182192092169091782353413) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935371515445091208531405936418009994898291054548021937388510752357875839485736572081212854238555981182192092169091782353413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935371515445091208531405936418009994898291054548021937388510752357875839485736572081212854238555981182192092169091782353413 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082F01AtanDown ^ 2)) * q11EdgeS003G011082F01AtanH1)) = q11EdgeS003G011082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F01AtanDown ^ 2) 0 5 q11EdgeS003G011082F01AtanH1 q11EdgeS003G011082F01AtanH0 q11EdgeS003G011082F01AtanH1_exact hBridge33
theorem q11EdgeS003G011082F01AtanP0_exact : (q11EdgeS003G011082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G011082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0915b6e11585a3f3 : q11EdgeS003G011082F01AtanP1 = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanP1_exact : (q11EdgeS003G011082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G011082F01AtanP1 = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0915b6e11585a3f3
  have hBridge2 : q11EdgeS003G011082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70188877663 : Int) * (70188877663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F01AtanDown ^ 2) = (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) := pow_two q11EdgeS003G011082F01AtanDown
  have hBridge10 : (q11EdgeS003G011082F01AtanDown ^ 2) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4926478547591580341569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F01AtanP0 * (q11EdgeS003G011082F01AtanDown ^ 2)) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4926478547591580341569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4926478547591580341569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F01AtanP0 * (q11EdgeS003G011082F01AtanDown ^ 2)) = q11EdgeS003G011082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F01AtanDown ^ 2) 0 q11EdgeS003G011082F01AtanP0 q11EdgeS003G011082F01AtanP1 q11EdgeS003G011082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_983f2e80ccd8cf98 : q11EdgeS003G011082F01AtanP2 = N3.frac (24270190879880046932483188941016894709381761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanP2_exact : (q11EdgeS003G011082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G011082F01AtanP2 = N3.frac (24270190879880046932483188941016894709381761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_983f2e80ccd8cf98
  have hBridge2 : q11EdgeS003G011082F01AtanP1 = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0915b6e11585a3f3
  have hBridge3 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70188877663 : Int) * (70188877663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F01AtanDown ^ 2) = (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) := pow_two q11EdgeS003G011082F01AtanDown
  have hBridge10 : (q11EdgeS003G011082F01AtanDown ^ 2) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4926478547591580341569 : Int) * (4926478547591580341569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24270190879880046932483188941016894709381761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F01AtanP1 * (q11EdgeS003G011082F01AtanDown ^ 2)) = N3.frac (24270190879880046932483188941016894709381761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24270190879880046932483188941016894709381761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24270190879880046932483188941016894709381761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F01AtanP1 * (q11EdgeS003G011082F01AtanDown ^ 2)) = q11EdgeS003G011082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F01AtanDown ^ 2) 1 q11EdgeS003G011082F01AtanP1 q11EdgeS003G011082F01AtanP2 q11EdgeS003G011082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_004fde3ad338feb5 : q11EdgeS003G011082F01AtanP3 = N3.frac (119566574715681872956895854570133535745404183165957038161198723009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanP3_exact : (q11EdgeS003G011082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G011082F01AtanP3 = N3.frac (119566574715681872956895854570133535745404183165957038161198723009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_004fde3ad338feb5
  have hBridge2 : q11EdgeS003G011082F01AtanP2 = N3.frac (24270190879880046932483188941016894709381761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_983f2e80ccd8cf98
  have hBridge3 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70188877663 : Int) * (70188877663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F01AtanDown ^ 2) = (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) := pow_two q11EdgeS003G011082F01AtanDown
  have hBridge10 : (q11EdgeS003G011082F01AtanDown ^ 2) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24270190879880046932483188941016894709381761 : Int) * (4926478547591580341569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (119566574715681872956895854570133535745404183165957038161198723009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F01AtanP2 * (q11EdgeS003G011082F01AtanDown ^ 2)) = N3.frac (119566574715681872956895854570133535745404183165957038161198723009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119566574715681872956895854570133535745404183165957038161198723009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (119566574715681872956895854570133535745404183165957038161198723009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F01AtanP2 * (q11EdgeS003G011082F01AtanDown ^ 2)) = q11EdgeS003G011082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F01AtanDown ^ 2) 2 q11EdgeS003G011082F01AtanP2 q11EdgeS003G011082F01AtanP3 q11EdgeS003G011082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a0fbd3886eb34381 : q11EdgeS003G011082F01AtanP4 = N3.frac (589042165345812606709465324717576884435551108953353766924084141155815296163150839461121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanP4_exact : (q11EdgeS003G011082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G011082F01AtanP4 = N3.frac (589042165345812606709465324717576884435551108953353766924084141155815296163150839461121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a0fbd3886eb34381
  have hBridge2 : q11EdgeS003G011082F01AtanP3 = N3.frac (119566574715681872956895854570133535745404183165957038161198723009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_004fde3ad338feb5
  have hBridge3 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70188877663 : Int) * (70188877663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F01AtanDown ^ 2) = (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) := pow_two q11EdgeS003G011082F01AtanDown
  have hBridge10 : (q11EdgeS003G011082F01AtanDown ^ 2) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119566574715681872956895854570133535745404183165957038161198723009 : Int) * (4926478547591580341569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (589042165345812606709465324717576884435551108953353766924084141155815296163150839461121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F01AtanP3 * (q11EdgeS003G011082F01AtanDown ^ 2)) = N3.frac (589042165345812606709465324717576884435551108953353766924084141155815296163150839461121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (589042165345812606709465324717576884435551108953353766924084141155815296163150839461121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (589042165345812606709465324717576884435551108953353766924084141155815296163150839461121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F01AtanP3 * (q11EdgeS003G011082F01AtanDown ^ 2)) = q11EdgeS003G011082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F01AtanDown ^ 2) 3 q11EdgeS003G011082F01AtanP3 q11EdgeS003G011082F01AtanP4 q11EdgeS003G011082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_09a027d1eed28f74 : q11EdgeS003G011082F01AtanP5 = N3.frac (2901903591203038408610148380942583112936626374133159121254520454552086351559667245885125315830866045075638849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanP5_exact : (q11EdgeS003G011082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G011082F01AtanP5 = N3.frac (2901903591203038408610148380942583112936626374133159121254520454552086351559667245885125315830866045075638849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_09a027d1eed28f74
  have hBridge2 : q11EdgeS003G011082F01AtanP4 = N3.frac (589042165345812606709465324717576884435551108953353766924084141155815296163150839461121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a0fbd3886eb34381
  have hBridge3 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70188877663 : Int) * (70188877663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F01AtanDown ^ 2) = (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) := pow_two q11EdgeS003G011082F01AtanDown
  have hBridge10 : (q11EdgeS003G011082F01AtanDown ^ 2) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (589042165345812606709465324717576884435551108953353766924084141155815296163150839461121 : Int) * (4926478547591580341569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2901903591203038408610148380942583112936626374133159121254520454552086351559667245885125315830866045075638849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F01AtanP4 * (q11EdgeS003G011082F01AtanDown ^ 2)) = N3.frac (2901903591203038408610148380942583112936626374133159121254520454552086351559667245885125315830866045075638849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2901903591203038408610148380942583112936626374133159121254520454552086351559667245885125315830866045075638849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2901903591203038408610148380942583112936626374133159121254520454552086351559667245885125315830866045075638849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F01AtanP4 * (q11EdgeS003G011082F01AtanDown ^ 2)) = q11EdgeS003G011082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F01AtanDown ^ 2) 4 q11EdgeS003G011082F01AtanP4 q11EdgeS003G011082F01AtanP5 q11EdgeS003G011082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bd17ef9d7f7ecc28 : q11EdgeS003G011082F01AtanP6 = N3.frac (14296165789240735758919117290596637114404553650849624865257995005364319003339421062068894860052064995571462519897202983732306014081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanP6_exact : (q11EdgeS003G011082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G011082F01AtanP6 = N3.frac (14296165789240735758919117290596637114404553650849624865257995005364319003339421062068894860052064995571462519897202983732306014081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bd17ef9d7f7ecc28
  have hBridge2 : q11EdgeS003G011082F01AtanP5 = N3.frac (2901903591203038408610148380942583112936626374133159121254520454552086351559667245885125315830866045075638849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_09a027d1eed28f74
  have hBridge3 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70188877663 : Int) * (70188877663 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4926478547591580341569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F01AtanDown ^ 2) = (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanDown) := pow_two q11EdgeS003G011082F01AtanDown
  have hBridge10 : (q11EdgeS003G011082F01AtanDown ^ 2) = N3.frac (4926478547591580341569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2901903591203038408610148380942583112936626374133159121254520454552086351559667245885125315830866045075638849 : Int) * (4926478547591580341569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14296165789240735758919117290596637114404553650849624865257995005364319003339421062068894860052064995571462519897202983732306014081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F01AtanP5 * (q11EdgeS003G011082F01AtanDown ^ 2)) = N3.frac (14296165789240735758919117290596637114404553650849624865257995005364319003339421062068894860052064995571462519897202983732306014081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14296165789240735758919117290596637114404553650849624865257995005364319003339421062068894860052064995571462519897202983732306014081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14296165789240735758919117290596637114404553650849624865257995005364319003339421062068894860052064995571462519897202983732306014081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F01AtanP5 * (q11EdgeS003G011082F01AtanDown ^ 2)) = q11EdgeS003G011082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F01AtanDown ^ 2) 5 q11EdgeS003G011082F01AtanP5 q11EdgeS003G011082F01AtanP6 q11EdgeS003G011082F01AtanP5_exact hBridge19
def q11EdgeS003G011082F01AtanSeries : QI := ⟨((9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977 : Rat) / (45045 * 2 ^ 520)), ((9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G011082F01AtanShifted : QI := ⟨((9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977 : Rat) / (45045 * 2 ^ 520)), ((9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G011082F01AtanPositive : QI := ⟨((4444276261911581124403695332387419914392415406859411503749732293811000354221586698968832005339934936536210078486680998539249295846508527127713573255247942045370129240618655557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4444276261914263354742834109152901484392230163403757380880082375162965017679898018511688033897271963681987598500793094240210985848234099148691399673814799085032557004766093499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G011082F01AtanValue : QI := ⟨((1657015058015 : Rat) / 1099511627776), ((1657015058017 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9685c997ce66682f : q11EdgeS003G011082F01AtanSeries.lo = N3.frac (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3e90898857d67dd : q11EdgeS003G011082F01AtanSeries.hi = N3.frac (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanSeries_exact : atser q11EdgeS003G011082F01AtanRatio = q11EdgeS003G011082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082F01AtanRatio q11EdgeS003G011082F01AtanDown q11EdgeS003G011082F01AtanUp q11EdgeS003G011082F01AtanH0 q11EdgeS003G011082F01AtanP6 q11EdgeS003G011082F01AtanSeries
    q11EdgeS003G011082F01AtanDown_exact q11EdgeS003G011082F01AtanUp_exact q11EdgeS003G011082F01AtanH0_exact q11EdgeS003G011082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F01AtanDown = N3.frac (70188877663) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082F01AtanUp = N3.frac (2193402427) (34359738368) := rfl
  have hBridge6 : q11EdgeS003G011082F01AtanH0 = N3.frac (8935371515445091208531405936418009994898291054548021937388510752357875839485736572081212854238555981182192092169091782353413) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1bc7fa4d67fd2319
  have hBridge7 : q11EdgeS003G011082F01AtanP6 = N3.frac (14296165789240735758919117290596637114404553650849624865257995005364319003339421062068894860052064995571462519897202983732306014081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bd17ef9d7f7ecc28
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (70188877663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70188877663 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G011082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (70188877663 : Int) * (8935371515445091208531405936418009994898291054548021937388510752357875839485736572081212854238555981182192092169091782353413 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (627163698171030421829487673164635659961827404955438371522002426899007036092207789091253230326813056780973810871422403421422327287513819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanH0) = N3.frac (627163698171030421829487673164635659961827404955438371522002426899007036092207789091253230326813056780973810871422403421422327287513819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70188877663 : Int) * (14296165789240735758919117290596637114404553650849624865257995005364319003339421062068894860052064995571462519897202983732306014081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1003431831630983843838883384621635382702146551289604335677036270364181215270696713390799191009803895784690019583054483561065405963210464372703 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanP6) = N3.frac (1003431831630983843838883384621635382702146551289604335677036270364181215270696713390799191009803895784690019583054483561065405963210464372703) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1003431831630983843838883384621635382702146551289604335677036270364181215270696713390799191009803895784690019583054483561065405963210464372703 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1003431831630983843838883384621635382702146551289604335677036270364181215270696713390799191009803895784690019583054483561065405963210464372703 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanP6) / (13 : Rat)) = N3.frac (1003431831630983843838883384621635382702146551289604335677036270364181215270696713390799191009803895784690019583054483561065405963210464372703) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((627163698171030421829487673164635659961827404955438371522002426899007036092207789091253230326813056780973810871422403421422327287513819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1003431831630983843838883384621635382702146551289604335677036270364181215270696713390799191009803895784690019583054483561065405963210464372703 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanH0) - ((q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanP6) / (13 : Rat))) = N3.frac (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((627163698171030421829487673164635659961827404955438371522002426899007036092207789091253230326813056780973810871422403421422327287513819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1003431831630983843838883384621635382702146551289604335677036270364181215270696713390799191009803895784690019583054483561065405963210464372703 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9856527041971416669847909806589735268819267363621678772507084298482035954004727607984980118228870805642790436171852922916047854893288695598049517766116291815767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanH0) + ((q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanP6) / (13 : Rat))) = N3.frac (9856527041971416669847909806589735268819267363621678772507084298482035954004727607984980118228870805642790436171852922916047854893288695598049517766116291815767) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2193402427 : Int) * 1099511627776 - (70188877663 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G011082F01AtanUp - q11EdgeS003G011082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9856527041971416669847909806589735268819267363621678772507084298482035954004727607984980118228870805642790436171852922916047854893288695598049517766116291815767 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanH0) + ((q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G011082F01AtanUp - q11EdgeS003G011082F01AtanDown)) = N3.frac (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G011082F01AtanSeries.lo = N3.frac (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9685c997ce66682f
  have hBridge52 : q11EdgeS003G011082F01AtanSeries.hi = N3.frac (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3e90898857d67dd
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanH0) - ((q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanP6) / (13 : Rat))) = q11EdgeS003G011082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanH0) + ((q11EdgeS003G011082F01AtanDown * q11EdgeS003G011082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G011082F01AtanUp - q11EdgeS003G011082F01AtanDown)) = q11EdgeS003G011082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4a03b575de18f1d9 : q11EdgeS003G011082F01AtanShifted.lo = N3.frac (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_399a1ff1a2c5026a : q11EdgeS003G011082F01AtanShifted.hi = N3.frac (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanShifted_exact : atanS q11EdgeS003G011082F01AtanReduced = q11EdgeS003G011082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082F01AtanReduced q11EdgeS003G011082F01AtanRatio q11EdgeS003G011082F01AtanIndex q11EdgeS003G011082F01AtanSeries q11EdgeS003G011082F01AtanShifted
    q11EdgeS003G011082F01AtanIndex_exact q11EdgeS003G011082F01AtanRatio_exact q11EdgeS003G011082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F01AtanSeries.lo = N3.frac (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9685c997ce66682f
  have hBridge5 : q11EdgeS003G011082F01AtanSeries.hi = N3.frac (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3e90898857d67dd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G011082F01AtanSeries.lo) = N3.frac (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G011082F01AtanSeries.hi) = N3.frac (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G011082F01AtanShifted.lo = N3.frac (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a03b575de18f1d9
  have hBridge17 : q11EdgeS003G011082F01AtanShifted.hi = N3.frac (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_399a1ff1a2c5026a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G011082F01AtanSeries.lo) = q11EdgeS003G011082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G011082F01AtanSeries.hi) = q11EdgeS003G011082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G011082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5f5dfde1a633be87 : q11EdgeS003G011082F01AtanPositive.lo = N3.frac (4444276261911581124403695332387419914392415406859411503749732293811000354221586698968832005339934936536210078486680998539249295846508527127713573255247942045370129240618655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a95e97ddeebf87ea : q11EdgeS003G011082F01AtanPositive.hi = N3.frac (4444276261914263354742834109152901484392230163403757380880082375162965017679898018511688033897271963681987598500793094240210985848234099148691399673814799085032557004766093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G011082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F01AtanPositive_exact : atanP q11EdgeS003G011082F01AtanMagnitude = q11EdgeS003G011082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082F01AtanMagnitude q11EdgeS003G011082F01AtanReduced q11EdgeS003G011082F01AtanShifted q11EdgeS003G011082F01AtanPositive
    q11EdgeS003G011082F01AtanReduced_exact q11EdgeS003G011082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F01AtanMagnitude = N3.frac (76612084955853049861) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (1 : Int) * 4890640646875000000 < (76612084955853049861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71721444308978049860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082F01AtanShifted.lo = N3.frac (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a03b575de18f1d9
  have hBridge24 : q11EdgeS003G011082F01AtanShifted.hi = N3.frac (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_399a1ff1a2c5026a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9856527042112035833296893676652319316035300539864124375843427923972486679251052477960116460587189994055285432012747327028411616221614149662523058577738132793687 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4444276261911581124403695332387419914392415406859411503749732293811000354221586698968832005339934936536210078486680998539249295846508527127713573255247942045370129240618655557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082F01AtanShifted.hi) = N3.frac (4444276261911581124403695332387419914392415406859411503749732293811000354221586698968832005339934936536210078486680998539249295846508527127713573255247942045370129240618655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9856527041971409716065316603871697465357411935688476646631483861523989712143373984209158292300647007404396738230855135014212144325717617414786192717598188983977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4444276261914263354742834109152901484392230163403757380880082375162965017679898018511688033897271963681987598500793094240210985848234099148691399673814799085032557004766093499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082F01AtanShifted.lo) = N3.frac (4444276261914263354742834109152901484392230163403757380880082375162965017679898018511688033897271963681987598500793094240210985848234099148691399673814799085032557004766093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082F01AtanPositive.lo = N3.frac (4444276261911581124403695332387419914392415406859411503749732293811000354221586698968832005339934936536210078486680998539249295846508527127713573255247942045370129240618655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f5dfde1a633be87
  have hBridge46 : q11EdgeS003G011082F01AtanPositive.hi = N3.frac (4444276261914263354742834109152901484392230163403757380880082375162965017679898018511688033897271963681987598500793094240210985848234099148691399673814799085032557004766093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a95e97ddeebf87ea
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4444276261911581124403695332387419914392415406859411503749732293811000354221586698968832005339934936536210078486680998539249295846508527127713573255247942045370129240618655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4444276261911581124403695332387419914392415406859411503749732293811000354221586698968832005339934936536210078486680998539249295846508527127713573255247942045370129240618655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082F01AtanShifted.hi) = q11EdgeS003G011082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4444276261914263354742834109152901484392230163403757380880082375162965017679898018511688033897271963681987598500793094240210985848234099148691399673814799085032557004766093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4444276261914263354742834109152901484392230163403757380880082375162965017679898018511688033897271963681987598500793094240210985848234099148691399673814799085032557004766093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082F01AtanShifted.lo) = q11EdgeS003G011082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082F01AtanValue_exact : atanI q11EdgeS003G011082F01AtanArgument = q11EdgeS003G011082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082F01AtanArgument q11EdgeS003G011082F01AtanMagnitude q11EdgeS003G011082F01AtanPositive q11EdgeS003G011082F01AtanValue
    q11EdgeS003G011082F01AtanMagnitude_exact q11EdgeS003G011082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F01AtanArgument = N3.frac (76612084955853049861) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (0 : Int) * 4890640646875000000 ≤ (76612084955853049861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76612084955853049861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082F01AtanPositive.lo = N3.frac (4444276261911581124403695332387419914392415406859411503749732293811000354221586698968832005339934936536210078486680998539249295846508527127713573255247942045370129240618655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f5dfde1a633be87
  have hBridge10 : q11EdgeS003G011082F01AtanPositive.hi = N3.frac (4444276261914263354742834109152901484392230163403757380880082375162965017679898018511688033897271963681987598500793094240210985848234099148691399673814799085032557004766093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a95e97ddeebf87ea
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1657015058015 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4444276261911581124403695332387419914392415406859411503749732293811000354221586698968832005339934936536210078486680998539249295846508527127713573255247942045370129240618655557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1491693953813790886405832717764610286894001899633600903938746016592754795965108167078461130100204596891917850525622654889298255862759428519995268231361869760112748749737951232 rfl
  have hInt13 : (4444276261911581124403695332387419914392415406859411503749732293811000354221586698968832005339934936536210078486680998539249295846508527127713573255247942045370129240618655557 : Int) * 1099511627776 < ((1657015058015 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1457303644839843324289049880107373789337970919646596164906751176925052141215863139415876896076202458285315963204896213082905570559428722081748402273906968639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G011082F01AtanPositive.lo) = N3.frac (1657015058015) 1099511627776 := root129_rdn_cert (1657015058015 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1657015058017 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4444276261914263354742834109152901484392230163403757380880082375162965017679898018511688033897271963681987598500793094240210985848234099148691399673814799085032557004766093499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1491839801416805639087079358917037197200913173099113515125938717754852325516249011676498768814337817579492872290183289330282371070623222599072890489613575865878453218101428223 rfl
  have hInt17 : (4444276261914263354742834109152901484392230163403757380880082375162965017679898018511688033897271963681987598500793094240210985848234099148691399673814799085032557004766093499 : Int) * 1099511627776 ≤ (1657015058017 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1457157797236828571607803238954946879031059646181083553719558475762954611664722294817839257362069237597740941440335578641921455351564928002670780015655262534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G011082F01AtanPositive.hi) = N3.frac (1657015058017) 1099511627776 := root129_rup_cert (1657015058017 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082F01AtanValue.lo = N3.frac (1657015058015) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G011082F01AtanValue.hi = N3.frac (1657015058017) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657015058015 : Int) * 1099511627776 = (1657015058015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082F01AtanPositive.lo) = q11EdgeS003G011082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657015058017 : Int) * 1099511627776 = (1657015058017 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082F01AtanPositive.hi) = q11EdgeS003G011082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082F01 : EV := ⟨⟨((1931039340151 : Rat) / 1099511627776), ((482759835039 : Rat) / 274877906944)⟩, ⟨((1491913034259 : Rat) / 1099511627776), ((372978258565 : Rat) / 274877906944)⟩, ⟨((1657015058015 : Rat) / 1099511627776), ((1657015058017 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G011082F01AtU_exact : edge q11EdgeS003G011082F01U q11EdgeS003G011082Y = q11EdgeS003G011082F01 := by
  refine q11Edge082_exact q11EdgeS003G011082F01U q11EdgeS003G011082Y q11EdgeS003G011082F01LogArgument q11EdgeS003G011082F01AtanArgument q11EdgeS003G011082F01LogValue q11EdgeS003G011082F01AtanValue q11EdgeS003G011082F01
    q11EdgeS003G011082F01LogArgument_exact q11EdgeS003G011082F01AtanArgument_exact q11EdgeS003G011082F01LogValue_exact q11EdgeS003G011082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F01U = N3.frac (76612084955853049861) (19764773452254445000) := rfl
  have hBridge5 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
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
  have hInt17 : 0 < (19764773452254445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19764773452254444999 rfl
  have hInt18 : (0 : Int) * 19764773452254445000 ≤ (76612084955853049861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76612084955853049861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082F01LogValue.lo = N3.frac (1491913034259) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G011082F01LogValue.hi = N3.frac (372978258565) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1491913034259 : Int) * (1099511627776 : Int) = (1491913034259 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.lo) = N3.frac (1491913034259) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (372978258565 : Int) * (274877906944 : Int) = (372978258565 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.hi) = N3.frac (372978258565) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082F01AtanValue.lo = N3.frac (1657015058015) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G011082F01AtanValue.hi = N3.frac (1657015058017) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1491913034259 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (392401406483 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.lo) - (1 : Rat)) = N3.frac (392401406483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21731598231112155838881464320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (76612084955853049861 : Int) * (392401406483 : Int) * (21731598231112155838881464320000 : Int) = (30062689890271821728521527648863 : Int) * 19764773452254445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.lo) - (1 : Rat))) = N3.frac (30062689890271821728521527648863) (21731598231112155838881464320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (1657015058015 : Int) * (543289955777803895972036608 : Int) = (202596629880302381336328125 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082F01AtanValue.lo) = N3.frac (202596629880302381336328125) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21731598231112155838881464320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21731598231112155838881464320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((30062689890271821728521527648863 : Int) * 543289955777803895972036608 + (202596629880302381336328125 : Int) * 21731598231112155838881464320000) * (21731598231112155838881464320000 : Int) = (38166555085483916981974652648863 : Int) * 21731598231112155838881464320000 * 543289955777803895972036608 := rfl
  have hBridge57 : ((q11EdgeS003G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F01AtanValue.lo)) = N3.frac (38166555085483916981974652648863) (21731598231112155838881464320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((372978258565 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (98100351621 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.hi) - (1 : Rat)) = N3.frac (98100351621) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5432899557778038959720366080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (76612084955853049861 : Int) * (98100351621 : Int) * (5432899557778038959720366080000 : Int) = (7515672472587108453369345174681 : Int) * 19764773452254445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.hi) - (1 : Rat))) = N3.frac (7515672472587108453369345174681) (5432899557778038959720366080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (1657015058017 : Int) * (543289955777803895972036608 : Int) = (202596629880546913368671875 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082F01AtanValue.hi) = N3.frac (202596629880546913368671875) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5432899557778038959720366080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5432899557778038959720366080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7515672472587108453369345174681 : Int) * 543289955777803895972036608 + (202596629880546913368671875 : Int) * 5432899557778038959720366080000) * (5432899557778038959720366080000 : Int) = (9541638771392577587056063924681 : Int) * 5432899557778038959720366080000 * 543289955777803895972036608 := rfl
  have hBridge77 : ((q11EdgeS003G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F01AtanValue.hi)) = N3.frac (9541638771392577587056063924681) (5432899557778038959720366080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21731598231112155838881464320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1931039340151 : Int) * 21731598231112155838881464320000 ≤ (38166555085483916981974652648863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9336179530654854326097373298688 rfl
  have hInt80 : (38166555085483916981974652648863 : Int) * 1099511627776 < ((1931039340151 : Int)+1) * 21731598231112155838881464320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12395418700457301512784091021311 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F01AtanValue.lo))) = N3.frac (1931039340151) 1099511627776 := root129_rdn_cert (1931039340151 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5432899557778038959720366080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1931039340156 : Int)-1) * 5432899557778038959720366080000 < (9541638771392577587056063924681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4350074340088855159273429139455 rfl
  have hInt84 : (9541638771392577587056063924681 : Int) * 1099511627776 ≤ (1931039340156 : Int) * 5432899557778038959720366080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1082825217689183800446936940544 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F01AtanValue.hi))) = N3.frac (1931039340156) 1099511627776 := root129_rup_cert (1931039340156 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082F01.g.lo = N3.frac (1931039340151) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1931039340151 : Int) * 1099511627776 = (1931039340151 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F01AtanValue.lo))) = q11EdgeS003G011082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082F01.g.hi = N3.frac (482759835039) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1931039340156 : Int) * 274877906944 = (482759835039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F01AtanValue.hi))) = q11EdgeS003G011082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082F01.l.lo = N3.frac (1491913034259) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1491913034259 : Int) * 1099511627776 = (1491913034259 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.lo) = q11EdgeS003G011082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082F01.l.hi = N3.frac (372978258565) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (372978258565 : Int) * 274877906944 = (372978258565 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F01LogValue.hi) = q11EdgeS003G011082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082F01.a.lo = N3.frac (1657015058015) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1657015058015 : Int) * 1099511627776 = (1657015058015 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G011082F01AtanValue.lo = q11EdgeS003G011082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082F01.a.hi = N3.frac (1657015058017) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1657015058017 : Int) * 1099511627776 = (1657015058017 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G011082F01AtanValue.hi = q11EdgeS003G011082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082F01_exact : edge (q11EdgeS003G011082X + frequencyEdge 1) q11EdgeS003G011082Y = q11EdgeS003G011082F01 := by
  rw [q11EdgeS003G011082F01U_exact]
  exact q11EdgeS003G011082F01AtU_exact

end Li2Lean.P0.Q11Data
end
