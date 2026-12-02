/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G005.Coordinates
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
def q11EdgeS000G005082P01U : Rat := ((79351197414071915447 : Rat) / 39063195136953702500)
def q11EdgeS000G005082P01LogArgument : Rat := ((6296754928222752162944796904947517209809 : Rat) / 1525933214307723392215291628458506250000)
def q11EdgeS000G005082P01AtanArgument : Rat := ((79351197414071915447 : Rat) / 377355503125000000)
theorem q11EdgeS000G005082P01U_exact : q11EdgeS000G005082X - pinnedEdge 1 = q11EdgeS000G005082P01U := by
  have hBridge1 : q11EdgeS000G005082X = N3.frac (187999791180859107769) (78126390273907405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78126390273907405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187999791180859107769 : Int) * 32 - (12 : Int) * 78126390273907405000) * (39063195136953702500 : Int) = (79351197414071915447 : Int) * 78126390273907405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G005082X - pinnedEdge 1) = N3.frac (79351197414071915447) (39063195136953702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G005082P01U = N3.frac (79351197414071915447) (39063195136953702500) := rfl
  have hInt9 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79351197414071915447 : Int) * 39063195136953702500 = (79351197414071915447 : Int) * 39063195136953702500 := rfl
  have hBridge12 : (q11EdgeS000G005082X - pinnedEdge 1) = q11EdgeS000G005082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G005082P01LogArgument_exact : q11EdgeS000G005082P01U ^ 2 + q11EdgeS000G005082Y ^ 2 = q11EdgeS000G005082P01LogArgument := by
  have hBridge1 : q11EdgeS000G005082P01U = N3.frac (79351197414071915447) (39063195136953702500) := rfl
  have hInt2 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79351197414071915447 : Int) * (79351197414071915447 : Int) * (1525933214307723392215291628458506250000 : Int) = (6296612531047013441060031279947517209809 : Int) * 39063195136953702500 * 39063195136953702500 := rfl
  have hBridge6 : (q11EdgeS000G005082P01U * q11EdgeS000G005082P01U) = N3.frac (6296612531047013441060031279947517209809) (1525933214307723392215291628458506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01U ^ 2) = (q11EdgeS000G005082P01U * q11EdgeS000G005082P01U) := pow_two q11EdgeS000G005082P01U
  have hBridge8 : (q11EdgeS000G005082P01U ^ 2) = N3.frac (6296612531047013441060031279947517209809) (1525933214307723392215291628458506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt10 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150942201250000 : Int) * (150942201250000 : Int) * (244149314289235742754446660553361 : Int) = (22783548118195501562500000000 : Int) * 15625278054781481 * 15625278054781481 := rfl
  have hBridge14 : (q11EdgeS000G005082Y * q11EdgeS000G005082Y) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G005082Y ^ 2) = (q11EdgeS000G005082Y * q11EdgeS000G005082Y) := pow_two q11EdgeS000G005082Y
  have hBridge16 : (q11EdgeS000G005082Y ^ 2) = N3.frac (22783548118195501562500000000) (244149314289235742754446660553361) := hBridge15.trans hBridge14
  have hInt17 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (244149314289235742754446660553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6296612531047013441060031279947517209809 : Int) * 244149314289235742754446660553361 + (22783548118195501562500000000 : Int) * 1525933214307723392215291628458506250000) * (1525933214307723392215291628458506250000 : Int) = (6296754928222752162944796904947517209809 : Int) * 1525933214307723392215291628458506250000 * 244149314289235742754446660553361 := rfl
  have hBridge21 : ((q11EdgeS000G005082P01U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = N3.frac (6296754928222752162944796904947517209809) (1525933214307723392215291628458506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G005082P01LogArgument = N3.frac (6296754928222752162944796904947517209809) (1525933214307723392215291628458506250000) := rfl
  have hInt23 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6296754928222752162944796904947517209809 : Int) * 1525933214307723392215291628458506250000 = (6296754928222752162944796904947517209809 : Int) * 1525933214307723392215291628458506250000 := rfl
  have hBridge26 : ((q11EdgeS000G005082P01U ^ 2) + (q11EdgeS000G005082Y ^ 2)) = q11EdgeS000G005082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G005082P01AtanArgument_exact : q11EdgeS000G005082P01U / q11EdgeS000G005082Y = q11EdgeS000G005082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G005082P01U = N3.frac (79351197414071915447) (39063195136953702500) := rfl
  have hBridge2 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
  have hInt3 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (377355503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (150942201250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79351197414071915447 : Int) * 15625278054781481 * (377355503125000000 : Int) = (79351197414071915447 : Int) * 39063195136953702500 * (150942201250000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G005082P01U / q11EdgeS000G005082Y) = N3.frac (79351197414071915447) (377355503125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G005082P01AtanArgument = N3.frac (79351197414071915447) (377355503125000000) := rfl
  have hInt10 : (377355503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (377355503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79351197414071915447 : Int) * 377355503125000000 = (79351197414071915447 : Int) * 377355503125000000 := rfl
  have hBridge13 : (q11EdgeS000G005082P01U / q11EdgeS000G005082Y) = q11EdgeS000G005082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G005082P01LogK : Int := 2
def q11EdgeS000G005082P01LogDown : Rat := ((567141077663 : Rat) / 549755813888)
def q11EdgeS000G005082P01LogUp : Rat := ((1134282155327 : Rat) / 1099511627776)
def q11EdgeS000G005082P01LogY : Rat := ((17385263775 : Rat) / 1116896891551)
theorem q11EdgeS000G005082P01LogK_exact : logRed q11EdgeS000G005082P01LogArgument = q11EdgeS000G005082P01LogK := by
  have hBridge1 : q11EdgeS000G005082P01LogArgument = N3.frac (6296754928222752162944796904947517209809) (1525933214307723392215291628458506250000) := rfl
  have hInt2 : (1525933214307723392215291628458506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (411817581993987873509197351503974603089 : Int) * 6296754928222752162944796904947517209809 + (-1699362963356066466962804458878366158482 : Int) * 1525933214307723392215291628458506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G005082P01LogArgument.num = (6296754928222752162944796904947517209809 : Int) ∧ q11EdgeS000G005082P01LogArgument.den = (1525933214307723392215291628458506250000 : Nat) := N3.canonical hInt2 (411817581993987873509197351503974603089) (-1699362963356066466962804458878366158482) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6296754928222752162944796904947517209809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6296754928222752162944796904947517209809 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6296754928222752162944796904947517209809 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1525933214307723392215291628458506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1525933214307723392215291628458506250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1525933214307723392215291628458506250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6296754928222752162944796904947517209809 : Int) * 1 * (6103732857230893568861166513834025000000 : Int) = (6296754928222752162944796904947517209809 : Int) * 1525933214307723392215291628458506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G005082P01LogArgument / pow2z (2 : Int)) = N3.frac (6296754928222752162944796904947517209809) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6296754928222752162944796904947517209809 : Int) * 3 ≤ (4 : Int) * 6103732857230893568861166513834025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5524666644255317786610275340493548370573 rfl
  have hBridge42 : (q11EdgeS000G005082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6103732857230893568861166513834025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6103732857230893568861166513834024999999 rfl
  have hInt45 : (2 : Int) * 6103732857230893568861166513834025000000 ≤ (6296754928222752162944796904947517209809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6682799070206469351112057687174501629427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G005082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G005082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G005082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6296754928222752162944796904947517209809 : Int) - (Nat.log2 1525933214307723392215291628458506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G005082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G005082P01LogDown_exact : rdn (q11EdgeS000G005082P01LogArgument / pow2z q11EdgeS000G005082P01LogK) = q11EdgeS000G005082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G005082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P01LogArgument = N3.frac (6296754928222752162944796904947517209809) (1525933214307723392215291628458506250000) := rfl
  have hInt10 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6296754928222752162944796904947517209809 : Int) * 1 * (6103732857230893568861166513834025000000 : Int) = (6296754928222752162944796904947517209809 : Int) * 1525933214307723392215291628458506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P01LogArgument / pow2z q11EdgeS000G005082P01LogK) = N3.frac (6296754928222752162944796904947517209809) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6103732857230893568861166513834025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134282155326 : Int) * 6103732857230893568861166513834025000000 ≤ (6296754928222752162944796904947517209809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2766072077302282014335922373100154054784 rfl
  have hInt18 : (6296754928222752162944796904947517209809 : Int) * 1099511627776 < ((1134282155326 : Int)+1) * 6103732857230893568861166513834025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3337660779928611554525244140733870945215 rfl
  have hBridge19 : (rdn (q11EdgeS000G005082P01LogArgument / pow2z q11EdgeS000G005082P01LogK)) = N3.frac (1134282155326) 1099511627776 := root129_rdn_cert (1134282155326 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P01LogDown = N3.frac (567141077663) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134282155326 : Int) * 549755813888 = (567141077663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G005082P01LogArgument / pow2z q11EdgeS000G005082P01LogK)) = q11EdgeS000G005082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P01LogUp_exact : rup (q11EdgeS000G005082P01LogArgument / pow2z q11EdgeS000G005082P01LogK) = q11EdgeS000G005082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G005082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G005082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G005082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P01LogArgument = N3.frac (6296754928222752162944796904947517209809) (1525933214307723392215291628458506250000) := rfl
  have hInt10 : (1525933214307723392215291628458506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6103732857230893568861166513834025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6296754928222752162944796904947517209809 : Int) * 1 * (6103732857230893568861166513834025000000 : Int) = (6296754928222752162944796904947517209809 : Int) * 1525933214307723392215291628458506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P01LogArgument / pow2z q11EdgeS000G005082P01LogK) = N3.frac (6296754928222752162944796904947517209809) (6103732857230893568861166513834025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6103732857230893568861166513834025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134282155327 : Int)-1) * 6103732857230893568861166513834025000000 < (6296754928222752162944796904947517209809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2766072077302282014335922373100154054783 rfl
  have hInt18 : (6296754928222752162944796904947517209809 : Int) * 1099511627776 ≤ (1134282155327 : Int) * 6103732857230893568861166513834025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3337660779928611554525244140733870945216 rfl
  have hBridge19 : (rup (q11EdgeS000G005082P01LogArgument / pow2z q11EdgeS000G005082P01LogK)) = N3.frac (1134282155327) 1099511627776 := root129_rup_cert (1134282155327 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G005082P01LogUp = N3.frac (1134282155327) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134282155327 : Int) * 1099511627776 = (1134282155327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G005082P01LogArgument / pow2z q11EdgeS000G005082P01LogK)) = q11EdgeS000G005082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G005082P01LogY_exact : logCoordinate q11EdgeS000G005082P01LogDown = q11EdgeS000G005082P01LogY := by
  have hBridge1 : q11EdgeS000G005082P01LogDown = N3.frac (567141077663) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((567141077663 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (17385263775 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G005082P01LogDown - (1 : Rat)) = N3.frac (17385263775) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((567141077663 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1116896891551 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G005082P01LogDown + (1 : Rat)) = N3.frac (1116896891551) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17385263775 : Int) * 549755813888 * (1116896891551 : Int) = (17385263775 : Int) * 549755813888 * (1116896891551 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G005082P01LogDown - (1 : Rat)) / (q11EdgeS000G005082P01LogDown + (1 : Rat))) = N3.frac (17385263775) (1116896891551) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G005082P01LogDown = ((q11EdgeS000G005082P01LogDown - (1 : Rat)) / (q11EdgeS000G005082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G005082P01LogDown = N3.frac (17385263775) (1116896891551) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt23 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17385263775 : Int) * 1116896891551 = (17385263775 : Int) * 1116896891551 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G005082P01LogDown = q11EdgeS000G005082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G005082P01LogH0 : Rat := ((3021105568109770219224455525807581153483542931024930243451667535469170851440916117980215100020291704035662915137697444876 : Rat) / 3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001)
def q11EdgeS000G005082P01LogH1 : Rat := ((2421964647347767894371796876791833876350116526014280327068325175468685251833654306062935493818401 : Rat) / 7264837638501610436344339024383545388366256168417023020291544299626742732893058553806332106707203)
def q11EdgeS000G005082P01LogH2 : Rat := ((1941572723818570191977121452602700381914319930491418882109860702095646176 : Rat) / 9706183505223921880780577525954655889300721192275838038640106800618184005)
def q11EdgeS000G005082P01LogH3 : Rat := ((222349490945273745068411506757817129207567796243 : Rat) / 1556153124267404309342870707370711195462957731201)
def q11EdgeS000G005082P01LogH4 : Rat := ((1247705959680716886572476 : Rat) / 11227127997206576296670409)
def q11EdgeS000G005082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P01LogP1 : Rat := ((302247396526327250625 : Rat) / 1247458666356286255185601)
def q11EdgeS000G005082P01LogP2 : Rat := ((91353488706942898167511619750471562890625 : Rat) / 1556153124267404309342870707370711195462957731201)
def q11EdgeS000G005082P01LogP3 : Rat := ((27611354125270728637950800810697941176747785305969433837890625 : Rat) / 1941236701044784376156115505190931177860144238455167607728021360123636801)
def q11EdgeS000G005082P01LogP4 : Rat := ((8345459898929543628630250758951237687944862324401963652245394051247314605712890625 : Rat) / 2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401)
def q11EdgeS000G005082P01LogP5 : Rat := ((2522393527266320713026661417362981198821519769865901864974452281420893250382217363378334140777587890625 : Rat) / 3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001)
def q11EdgeS000G005082P01LogP6 : Rat := ((762386876631104884213550245018442580264186151233785098437674662113787620067518715692379452125978525110578596591949462890625 : Rat) / 3768399929483237550253287088891275676646714559965576615974649540340507595342563367639010258018673929098277808164542350492880478035424778561513601)
theorem q11EdgeS000G005082P01LogH6_exact : hsum (q11EdgeS000G005082P01LogY ^ 2) 6 0 = q11EdgeS000G005082P01LogH6 := by
  have hBridge1 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt2 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge6 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge8 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G005082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G005082P01LogH5_exact : hsum (q11EdgeS000G005082P01LogY ^ 2) 5 1 = q11EdgeS000G005082P01LogH5 := by
  have hBridge1 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt2 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge6 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge8 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302247396526327250625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1247458666356286255185601 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH6)) = q11EdgeS000G005082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P01LogY ^ 2) 5 0 q11EdgeS000G005082P01LogH6 q11EdgeS000G005082P01LogH5 q11EdgeS000G005082P01LogH6_exact hBridge32
theorem q11EdgeS000G005082P01LogH4_exact : hsum (q11EdgeS000G005082P01LogY ^ 2) 4 2 = q11EdgeS000G005082P01LogH4 := by
  have hBridge1 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt2 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge6 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge8 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P01LogH4 = N3.frac (1247705959680716886572476) (11227127997206576296670409) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302247396526327250625 : Int) * (1 : Int) * (1247458666356286255185601 : Int) = (27477036047847931875 : Int) * 1247458666356286255185601 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH5) = N3.frac (27477036047847931875) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11227127997206576296670409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1247458666356286255185601 + (27477036047847931875 : Int) * 9) * (11227127997206576296670409 : Int) = (1247705959680716886572476 : Int) * 9 * 1247458666356286255185601 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH5)) = N3.frac (1247705959680716886572476) (11227127997206576296670409) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11227127997206576296670409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11227127997206576296670409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1247705959680716886572476 : Int) * 11227127997206576296670409 = (1247705959680716886572476 : Int) * 11227127997206576296670409 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH5)) = q11EdgeS000G005082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P01LogY ^ 2) 4 1 q11EdgeS000G005082P01LogH5 q11EdgeS000G005082P01LogH4 q11EdgeS000G005082P01LogH5_exact hBridge32
theorem q11EdgeS000G005082P01LogH3_exact : hsum (q11EdgeS000G005082P01LogY ^ 2) 3 3 = q11EdgeS000G005082P01LogH3 := by
  have hBridge1 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt2 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge6 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge8 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P01LogH3 = N3.frac (222349490945273745068411506757817129207567796243) (1556153124267404309342870707370711195462957731201) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P01LogH4 = N3.frac (1247705959680716886572476) (11227127997206576296670409) := rfl
  have hInt19 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11227127997206576296670409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1556153124267404309342870707370711195462957731201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302247396526327250625 : Int) * (1247705959680716886572476 : Int) * (1556153124267404309342870707370711195462957731201 : Int) = (41901764215986590858548562001244141430977500 : Int) * 1247458666356286255185601 * 11227127997206576296670409 := rfl
  have hBridge23 : ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH4) = N3.frac (41901764215986590858548562001244141430977500) (1556153124267404309342870707370711195462957731201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1556153124267404309342870707370711195462957731201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1556153124267404309342870707370711195462957731201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1556153124267404309342870707370711195462957731201 + (41901764215986590858548562001244141430977500 : Int) * 7) * (1556153124267404309342870707370711195462957731201 : Int) = (222349490945273745068411506757817129207567796243 : Int) * 7 * 1556153124267404309342870707370711195462957731201 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH4)) = N3.frac (222349490945273745068411506757817129207567796243) (1556153124267404309342870707370711195462957731201) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1556153124267404309342870707370711195462957731201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1556153124267404309342870707370711195462957731201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (222349490945273745068411506757817129207567796243 : Int) * 1556153124267404309342870707370711195462957731201 = (222349490945273745068411506757817129207567796243 : Int) * 1556153124267404309342870707370711195462957731201 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH4)) = q11EdgeS000G005082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P01LogY ^ 2) 3 2 q11EdgeS000G005082P01LogH4 q11EdgeS000G005082P01LogH3 q11EdgeS000G005082P01LogH4_exact hBridge32
theorem q11EdgeS000G005082P01LogH2_exact : hsum (q11EdgeS000G005082P01LogY ^ 2) 2 4 = q11EdgeS000G005082P01LogH2 := by
  have hBridge1 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt2 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge6 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge8 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P01LogH2 = N3.frac (1941572723818570191977121452602700381914319930491418882109860702095646176) (9706183505223921880780577525954655889300721192275838038640106800618184005) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P01LogH3 = N3.frac (222349490945273745068411506757817129207567796243) (1556153124267404309342870707370711195462957731201) := rfl
  have hInt19 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1556153124267404309342870707370711195462957731201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1941236701044784376156115505190931177860144238455167607728021360123636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302247396526327250625 : Int) * (222349490945273745068411506757817129207567796243 : Int) * (1941236701044784376156115505190931177860144238455167607728021360123636801 : Int) = (67204554757163164201189482353840810835138407250254876367868394401875 : Int) * 1247458666356286255185601 * 1556153124267404309342870707370711195462957731201 := rfl
  have hBridge23 : ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH3) = N3.frac (67204554757163164201189482353840810835138407250254876367868394401875) (1941236701044784376156115505190931177860144238455167607728021360123636801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1941236701044784376156115505190931177860144238455167607728021360123636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9706183505223921880780577525954655889300721192275838038640106800618184005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1941236701044784376156115505190931177860144238455167607728021360123636801 + (67204554757163164201189482353840810835138407250254876367868394401875 : Int) * 5) * (9706183505223921880780577525954655889300721192275838038640106800618184005 : Int) = (1941572723818570191977121452602700381914319930491418882109860702095646176 : Int) * 5 * 1941236701044784376156115505190931177860144238455167607728021360123636801 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH3)) = N3.frac (1941572723818570191977121452602700381914319930491418882109860702095646176) (9706183505223921880780577525954655889300721192275838038640106800618184005) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9706183505223921880780577525954655889300721192275838038640106800618184005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9706183505223921880780577525954655889300721192275838038640106800618184005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1941572723818570191977121452602700381914319930491418882109860702095646176 : Int) * 9706183505223921880780577525954655889300721192275838038640106800618184005 = (1941572723818570191977121452602700381914319930491418882109860702095646176 : Int) * 9706183505223921880780577525954655889300721192275838038640106800618184005 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH3)) = q11EdgeS000G005082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P01LogY ^ 2) 2 3 q11EdgeS000G005082P01LogH3 q11EdgeS000G005082P01LogH2 q11EdgeS000G005082P01LogH3_exact hBridge32
theorem q11EdgeS000G005082P01LogH1_exact : hsum (q11EdgeS000G005082P01LogY ^ 2) 1 5 = q11EdgeS000G005082P01LogH1 := by
  have hBridge1 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt2 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge6 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge8 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P01LogH1 = N3.frac (2421964647347767894371796876791833876350116526014280327068325175468685251833654306062935493818401) (7264837638501610436344339024383545388366256168417023020291544299626742732893058553806332106707203) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P01LogH2 = N3.frac (1941572723818570191977121452602700381914319930491418882109860702095646176) (9706183505223921880780577525954655889300721192275838038640106800618184005) := rfl
  have hInt19 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9706183505223921880780577525954655889300721192275838038640106800618184005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302247396526327250625 : Int) * (1941572723818570191977121452602700381914319930491418882109860702095646176 : Int) * (2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401 : Int) = (117367060188138530116845110217360076010378847313106768159025197701446956433818264719374972000 : Int) * 1247458666356286255185601 * 9706183505223921880780577525954655889300721192275838038640106800618184005 := rfl
  have hBridge23 : ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH2) = N3.frac (117367060188138530116845110217360076010378847313106768159025197701446956433818264719374972000) (2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7264837638501610436344339024383545388366256168417023020291544299626742732893058553806332106707203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401 + (117367060188138530116845110217360076010378847313106768159025197701446956433818264719374972000 : Int) * 3) * (7264837638501610436344339024383545388366256168417023020291544299626742732893058553806332106707203 : Int) = (2421964647347767894371796876791833876350116526014280327068325175468685251833654306062935493818401 : Int) * 3 * 2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH2)) = N3.frac (2421964647347767894371796876791833876350116526014280327068325175468685251833654306062935493818401) (7264837638501610436344339024383545388366256168417023020291544299626742732893058553806332106707203) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7264837638501610436344339024383545388366256168417023020291544299626742732893058553806332106707203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7264837638501610436344339024383545388366256168417023020291544299626742732893058553806332106707203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2421964647347767894371796876791833876350116526014280327068325175468685251833654306062935493818401 : Int) * 7264837638501610436344339024383545388366256168417023020291544299626742732893058553806332106707203 = (2421964647347767894371796876791833876350116526014280327068325175468685251833654306062935493818401 : Int) * 7264837638501610436344339024383545388366256168417023020291544299626742732893058553806332106707203 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH2)) = q11EdgeS000G005082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P01LogY ^ 2) 1 4 q11EdgeS000G005082P01LogH2 q11EdgeS000G005082P01LogH1 q11EdgeS000G005082P01LogH2_exact hBridge32
theorem q11EdgeS000G005082P01LogH0_exact : hsum (q11EdgeS000G005082P01LogY ^ 2) 0 6 = q11EdgeS000G005082P01LogH0 := by
  have hBridge1 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt2 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge6 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge8 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G005082P01LogH0 = N3.frac (3021105568109770219224455525807581153483542931024930243451667535469170851440916117980215100020291704035662915137697444876) (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G005082P01LogH1 = N3.frac (2421964647347767894371796876791833876350116526014280327068325175468685251833654306062935493818401) (7264837638501610436344339024383545388366256168417023020291544299626742732893058553806332106707203) := rfl
  have hInt19 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7264837638501610436344339024383545388366256168417023020291544299626742732893058553806332106707203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (302247396526327250625 : Int) * (2421964647347767894371796876791833876350116526014280327068325175468685251833654306062935493818401 : Int) * (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 : Int) = (244010836379889048811925678642205961631405499625158509568634017466850184346076681184267425293127635270653893787916875 : Int) * 1247458666356286255185601 * 7264837638501610436344339024383545388366256168417023020291544299626742732893058553806332106707203 := rfl
  have hBridge23 : ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH1) = N3.frac (244010836379889048811925678642205961631405499625158509568634017466850184346076681184267425293127635270653893787916875) (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 + (244010836379889048811925678642205961631405499625158509568634017466850184346076681184267425293127635270653893787916875 : Int) * 1) * (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 : Int) = (3021105568109770219224455525807581153483542931024930243451667535469170851440916117980215100020291704035662915137697444876 : Int) * 1 * 3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH1)) = N3.frac (3021105568109770219224455525807581153483542931024930243451667535469170851440916117980215100020291704035662915137697444876) (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3021105568109770219224455525807581153483542931024930243451667535469170851440916117980215100020291704035662915137697444876 : Int) * 3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 = (3021105568109770219224455525807581153483542931024930243451667535469170851440916117980215100020291704035662915137697444876 : Int) * 3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G005082P01LogY ^ 2) * q11EdgeS000G005082P01LogH1)) = q11EdgeS000G005082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G005082P01LogY ^ 2) 0 5 q11EdgeS000G005082P01LogH1 q11EdgeS000G005082P01LogH0 q11EdgeS000G005082P01LogH1_exact hBridge32
theorem q11EdgeS000G005082P01LogP0_exact : (q11EdgeS000G005082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P01LogP0 := by
  have hBridge1 : q11EdgeS000G005082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G005082P01LogP1_exact : (q11EdgeS000G005082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P01LogP1 := by
  have hBridge1 : q11EdgeS000G005082P01LogP1 = N3.frac (302247396526327250625) (1247458666356286255185601) := rfl
  have hBridge2 : q11EdgeS000G005082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt4 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge8 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge10 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (302247396526327250625 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1 * 1247458666356286255185601 := rfl
  have hBridge15 : (q11EdgeS000G005082P01LogP0 * (q11EdgeS000G005082P01LogY ^ 2)) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (302247396526327250625 : Int) * 1247458666356286255185601 = (302247396526327250625 : Int) * 1247458666356286255185601 := rfl
  have hBridge19 : (q11EdgeS000G005082P01LogP0 * (q11EdgeS000G005082P01LogY ^ 2)) = q11EdgeS000G005082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P01LogY ^ 2) 0 q11EdgeS000G005082P01LogP0 q11EdgeS000G005082P01LogP1 q11EdgeS000G005082P01LogP0_exact hBridge19
theorem q11EdgeS000G005082P01LogP2_exact : (q11EdgeS000G005082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P01LogP2 := by
  have hBridge1 : q11EdgeS000G005082P01LogP2 = N3.frac (91353488706942898167511619750471562890625) (1556153124267404309342870707370711195462957731201) := rfl
  have hBridge2 : q11EdgeS000G005082P01LogP1 = N3.frac (302247396526327250625) (1247458666356286255185601) := rfl
  have hBridge3 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt4 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge8 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge10 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge9.trans hBridge8
  have hInt11 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1556153124267404309342870707370711195462957731201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (302247396526327250625 : Int) * (302247396526327250625 : Int) * (1556153124267404309342870707370711195462957731201 : Int) = (91353488706942898167511619750471562890625 : Int) * 1247458666356286255185601 * 1247458666356286255185601 := rfl
  have hBridge15 : (q11EdgeS000G005082P01LogP1 * (q11EdgeS000G005082P01LogY ^ 2)) = N3.frac (91353488706942898167511619750471562890625) (1556153124267404309342870707370711195462957731201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1556153124267404309342870707370711195462957731201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1556153124267404309342870707370711195462957731201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91353488706942898167511619750471562890625 : Int) * 1556153124267404309342870707370711195462957731201 = (91353488706942898167511619750471562890625 : Int) * 1556153124267404309342870707370711195462957731201 := rfl
  have hBridge19 : (q11EdgeS000G005082P01LogP1 * (q11EdgeS000G005082P01LogY ^ 2)) = q11EdgeS000G005082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P01LogY ^ 2) 1 q11EdgeS000G005082P01LogP1 q11EdgeS000G005082P01LogP2 q11EdgeS000G005082P01LogP1_exact hBridge19
theorem q11EdgeS000G005082P01LogP3_exact : (q11EdgeS000G005082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P01LogP3 := by
  have hBridge1 : q11EdgeS000G005082P01LogP3 = N3.frac (27611354125270728637950800810697941176747785305969433837890625) (1941236701044784376156115505190931177860144238455167607728021360123636801) := rfl
  have hBridge2 : q11EdgeS000G005082P01LogP2 = N3.frac (91353488706942898167511619750471562890625) (1556153124267404309342870707370711195462957731201) := rfl
  have hBridge3 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt4 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge8 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge10 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge9.trans hBridge8
  have hInt11 : (1556153124267404309342870707370711195462957731201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1941236701044784376156115505190931177860144238455167607728021360123636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91353488706942898167511619750471562890625 : Int) * (302247396526327250625 : Int) * (1941236701044784376156115505190931177860144238455167607728021360123636801 : Int) = (27611354125270728637950800810697941176747785305969433837890625 : Int) * 1556153124267404309342870707370711195462957731201 * 1247458666356286255185601 := rfl
  have hBridge15 : (q11EdgeS000G005082P01LogP2 * (q11EdgeS000G005082P01LogY ^ 2)) = N3.frac (27611354125270728637950800810697941176747785305969433837890625) (1941236701044784376156115505190931177860144238455167607728021360123636801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1941236701044784376156115505190931177860144238455167607728021360123636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1941236701044784376156115505190931177860144238455167607728021360123636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27611354125270728637950800810697941176747785305969433837890625 : Int) * 1941236701044784376156115505190931177860144238455167607728021360123636801 = (27611354125270728637950800810697941176747785305969433837890625 : Int) * 1941236701044784376156115505190931177860144238455167607728021360123636801 := rfl
  have hBridge19 : (q11EdgeS000G005082P01LogP2 * (q11EdgeS000G005082P01LogY ^ 2)) = q11EdgeS000G005082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P01LogY ^ 2) 2 q11EdgeS000G005082P01LogP2 q11EdgeS000G005082P01LogP3 q11EdgeS000G005082P01LogP2_exact hBridge19
theorem q11EdgeS000G005082P01LogP4_exact : (q11EdgeS000G005082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P01LogP4 := by
  have hBridge1 : q11EdgeS000G005082P01LogP4 = N3.frac (8345459898929543628630250758951237687944862324401963652245394051247314605712890625) (2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401) := rfl
  have hBridge2 : q11EdgeS000G005082P01LogP3 = N3.frac (27611354125270728637950800810697941176747785305969433837890625) (1941236701044784376156115505190931177860144238455167607728021360123636801) := rfl
  have hBridge3 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt4 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge8 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge10 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge9.trans hBridge8
  have hInt11 : (1941236701044784376156115505190931177860144238455167607728021360123636801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27611354125270728637950800810697941176747785305969433837890625 : Int) * (302247396526327250625 : Int) * (2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401 : Int) = (8345459898929543628630250758951237687944862324401963652245394051247314605712890625 : Int) * 1941236701044784376156115505190931177860144238455167607728021360123636801 * 1247458666356286255185601 := rfl
  have hBridge15 : (q11EdgeS000G005082P01LogP3 * (q11EdgeS000G005082P01LogY ^ 2)) = N3.frac (8345459898929543628630250758951237687944862324401963652245394051247314605712890625) (2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8345459898929543628630250758951237687944862324401963652245394051247314605712890625 : Int) * 2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401 = (8345459898929543628630250758951237687944862324401963652245394051247314605712890625 : Int) * 2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401 := rfl
  have hBridge19 : (q11EdgeS000G005082P01LogP3 * (q11EdgeS000G005082P01LogY ^ 2)) = q11EdgeS000G005082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P01LogY ^ 2) 3 q11EdgeS000G005082P01LogP3 q11EdgeS000G005082P01LogP4 q11EdgeS000G005082P01LogP3_exact hBridge19
theorem q11EdgeS000G005082P01LogP5_exact : (q11EdgeS000G005082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P01LogP5 := by
  have hBridge1 : q11EdgeS000G005082P01LogP5 = N3.frac (2522393527266320713026661417362981198821519769865901864974452281420893250382217363378334140777587890625) (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001) := rfl
  have hBridge2 : q11EdgeS000G005082P01LogP4 = N3.frac (8345459898929543628630250758951237687944862324401963652245394051247314605712890625) (2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401) := rfl
  have hBridge3 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt4 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge8 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge10 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge9.trans hBridge8
  have hInt11 : (2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8345459898929543628630250758951237687944862324401963652245394051247314605712890625 : Int) * (302247396526327250625 : Int) * (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 : Int) = (2522393527266320713026661417362981198821519769865901864974452281420893250382217363378334140777587890625 : Int) * 2421612546167203478781446341461181796122085389472341006763848099875580910964352851268777368902401 * 1247458666356286255185601 := rfl
  have hBridge15 : (q11EdgeS000G005082P01LogP4 * (q11EdgeS000G005082P01LogY ^ 2)) = N3.frac (2522393527266320713026661417362981198821519769865901864974452281420893250382217363378334140777587890625) (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2522393527266320713026661417362981198821519769865901864974452281420893250382217363378334140777587890625 : Int) * 3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 = (2522393527266320713026661417362981198821519769865901864974452281420893250382217363378334140777587890625 : Int) * 3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 := rfl
  have hBridge19 : (q11EdgeS000G005082P01LogP4 * (q11EdgeS000G005082P01LogY ^ 2)) = q11EdgeS000G005082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P01LogY ^ 2) 4 q11EdgeS000G005082P01LogP4 q11EdgeS000G005082P01LogP5 q11EdgeS000G005082P01LogP4_exact hBridge19
theorem q11EdgeS000G005082P01LogP6_exact : (q11EdgeS000G005082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P01LogP6 := by
  have hBridge1 : q11EdgeS000G005082P01LogP6 = N3.frac (762386876631104884213550245018442580264186151233785098437674662113787620067518715692379452125978525110578596591949462890625) (3768399929483237550253287088891275676646714559965576615974649540340507595342563367639010258018673929098277808164542350492880478035424778561513601) := rfl
  have hBridge2 : q11EdgeS000G005082P01LogP5 = N3.frac (2522393527266320713026661417362981198821519769865901864974452281420893250382217363378334140777587890625) (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001) := rfl
  have hBridge3 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hInt4 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge8 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge10 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge9.trans hBridge8
  have hInt11 : (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3768399929483237550253287088891275676646714559965576615974649540340507595342563367639010258018673929098277808164542350492880478035424778561513601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2522393527266320713026661417362981198821519769865901864974452281420893250382217363378334140777587890625 : Int) * (302247396526327250625 : Int) * (3768399929483237550253287088891275676646714559965576615974649540340507595342563367639010258018673929098277808164542350492880478035424778561513601 : Int) = (762386876631104884213550245018442580264186151233785098437674662113787620067518715692379452125978525110578596591949462890625 : Int) * 3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 * 1247458666356286255185601 := rfl
  have hBridge15 : (q11EdgeS000G005082P01LogP5 * (q11EdgeS000G005082P01LogY ^ 2)) = N3.frac (762386876631104884213550245018442580264186151233785098437674662113787620067518715692379452125978525110578596591949462890625) (3768399929483237550253287088891275676646714559965576615974649540340507595342563367639010258018673929098277808164542350492880478035424778561513601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3768399929483237550253287088891275676646714559965576615974649540340507595342563367639010258018673929098277808164542350492880478035424778561513601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3768399929483237550253287088891275676646714559965576615974649540340507595342563367639010258018673929098277808164542350492880478035424778561513601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (762386876631104884213550245018442580264186151233785098437674662113787620067518715692379452125978525110578596591949462890625 : Int) * 3768399929483237550253287088891275676646714559965576615974649540340507595342563367639010258018673929098277808164542350492880478035424778561513601 = (762386876631104884213550245018442580264186151233785098437674662113787620067518715692379452125978525110578596591949462890625 : Int) * 3768399929483237550253287088891275676646714559965576615974649540340507595342563367639010258018673929098277808164542350492880478035424778561513601 := rfl
  have hBridge19 : (q11EdgeS000G005082P01LogP5 * (q11EdgeS000G005082P01LogY ^ 2)) = q11EdgeS000G005082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P01LogY ^ 2) 5 q11EdgeS000G005082P01LogP5 q11EdgeS000G005082P01LogP6 q11EdgeS000G005082P01LogP5_exact hBridge19
def q11EdgeS000G005082P01LogPositive : QI := ⟨((779239417483 : Rat) / 549755813888), ((194809854371 : Rat) / 137438953472)⟩
theorem q11EdgeS000G005082P01LogPositive_exact : logPos q11EdgeS000G005082P01LogArgument q11EdgeS000G005082P01LogK = q11EdgeS000G005082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G005082P01LogArgument q11EdgeS000G005082P01LogK q11EdgeS000G005082P01LogDown q11EdgeS000G005082P01LogUp q11EdgeS000G005082P01LogY q11EdgeS000G005082P01LogH0 q11EdgeS000G005082P01LogP6 q11EdgeS000G005082P01LogPositive
    q11EdgeS000G005082P01LogDown_exact q11EdgeS000G005082P01LogUp_exact q11EdgeS000G005082P01LogY_exact q11EdgeS000G005082P01LogH0_exact q11EdgeS000G005082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P01LogDown = N3.frac (567141077663) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G005082P01LogUp = N3.frac (1134282155327) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082P01LogY = N3.frac (17385263775) (1116896891551) := rfl
  have hBridge7 : q11EdgeS000G005082P01LogH0 = N3.frac (3021105568109770219224455525807581153483542931024930243451667535469170851440916117980215100020291704035662915137697444876) (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001) := rfl
  have hBridge8 : q11EdgeS000G005082P01LogP6 = N3.frac (762386876631104884213550245018442580264186151233785098437674662113787620067518715692379452125978525110578596591949462890625) (3768399929483237550253287088891275676646714559965576615974649540340507595342563367639010258018673929098277808164542350492880478035424778561513601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (567141077663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567141077662 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G005082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1116896891551 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1116896891550 rfl
  have hInt15 : (0 : Int) * 1116896891551 ≤ (17385263775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17385263775 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G005082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17385263775 : Int) * (3021105568109770219224455525807581153483542931024930243451667535469170851440916117980215100020291704035662915137697444876 : Int) * (3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551 : Int) = (52522717193709583415856735246921118248030153977405043383382206567735703632841665538735059745090779127104231786654310525312782166900 : Int) * 1116896891551 * 3020861557273390330175643600128938947521911525525305084942098901451704001256570041299030832594998576400392261243909528001 := rfl
  have hBridge21 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogH0) = N3.frac (52522717193709583415856735246921118248030153977405043383382206567735703632841665538735059745090779127104231786654310525312782166900) (3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (52522717193709583415856735246921118248030153977405043383382206567735703632841665538735059745090779127104231786654310525312782166900 : Int) * (3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551 : Int) = (105045434387419166831713470493842236496060307954810086766764413135471407265683331077470119490181558254208463573308621050625564333800 : Int) * 1 * 3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogH0)) = N3.frac (105045434387419166831713470493842236496060307954810086766764413135471407265683331077470119490181558254208463573308621050625564333800) (3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3768399929483237550253287088891275676646714559965576615974649540340507595342563367639010258018673929098277808164542350492880478035424778561513601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4208914167360835617637616502302667626249729695222325311945419721822923911327614790320252983067259383520910252326422840001993358673936866437237046198508485151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17385263775 : Int) * (762386876631104884213550245018442580264186151233785098437674662113787620067518715692379452125978525110578596591949462890625 : Int) * (4208914167360835617637616502302667626249729695222325311945419721822923911327614790320252983067259383520910252326422840001993358673936866437237046198508485151 : Int) = (13254296948830141781743404438861503997584485424901395628003314398482196839203296182061248532600121189032869944620357453823089599609375 : Int) * 1116896891551 * 3768399929483237550253287088891275676646714559965576615974649540340507595342563367639010258018673929098277808164542350492880478035424778561513601 := rfl
  have hBridge31 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogP6) = N3.frac (13254296948830141781743404438861503997584485424901395628003314398482196839203296182061248532600121189032869944620357453823089599609375) (4208914167360835617637616502302667626249729695222325311945419721822923911327614790320252983067259383520910252326422840001993358673936866437237046198508485151) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1116896891551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (17385263775 : Int) * (17385263775 : Int) * (1247458666356286255185601 : Int) = (302247396526327250625 : Int) * 1116896891551 * 1116896891551 := rfl
  have hBridge36 : (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) = N3.frac (302247396526327250625) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G005082P01LogY ^ 2) = (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogY) := pow_two q11EdgeS000G005082P01LogY
  have hBridge38 : (q11EdgeS000G005082P01LogY ^ 2) = N3.frac (302247396526327250625) (1247458666356286255185601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1247458666356286255185601 - (302247396526327250625 : Int) * 1) * (1247458666356286255185601 : Int) = (1247156418959759927934976 : Int) * 1 * 1247458666356286255185601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G005082P01LogY ^ 2)) = N3.frac (1247156418959759927934976) (1247458666356286255185601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4208914167360835617637616502302667626249729695222325311945419721822923911327614790320252983067259383520910252326422840001993358673936866437237046198508485151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1247458666356286255185601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4207894387400507654838037786349971408227654507563861452208711866893830715333262702986956374553209645343421872274322859896976844525445395764053468865181515776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1247156418959759927934976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13254296948830141781743404438861503997584485424901395628003314398482196839203296182061248532600121189032869944620357453823089599609375 : Int) * 1247458666356286255185601 * (4207894387400507654838037786349971408227654507563861452208711866893830715333262702986956374553209645343421872274322859896976844525445395764053468865181515776 : Int) = (13254296948830141781743404438861503997584485424901395628003314398482196839203296182061248532600121189032869944620357453823089599609375 : Int) * 4208914167360835617637616502302667626249729695222325311945419721822923911327614790320252983067259383520910252326422840001993358673936866437237046198508485151 * (1247156418959759927934976 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogP6) / ((1 : Rat) - (q11EdgeS000G005082P01LogY ^ 2))) = N3.frac (13254296948830141781743404438861503997584485424901395628003314398482196839203296182061248532600121189032869944620357453823089599609375) (4207894387400507654838037786349971408227654507563861452208711866893830715333262702986956374553209645343421872274322859896976844525445395764053468865181515776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4207894387400507654838037786349971408227654507563861452208711866893830715333262702986956374553209645343421872274322859896976844525445395764053468865181515776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13254296948830141781743404438861503997584485424901395628003314398482196839203296182061248532600121189032869944620357453823089599609375 : Int) * (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 : Int) = (13254296948830141781743404438861503997584485424901395628003314398482196839203296182061248532600121189032869944620357453823089599609375 : Int) * 1 * 4207894387400507654838037786349971408227654507563861452208711866893830715333262702986956374553209645343421872274322859896976844525445395764053468865181515776 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogP6) / ((1 : Rat) - (q11EdgeS000G005082P01LogY ^ 2)))) = N3.frac (13254296948830141781743404438861503997584485424901395628003314398482196839203296182061248532600121189032869944620357453823089599609375) (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G005082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G005082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G005082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G005082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1134282155327 : Int) * 549755813888 - (567141077663 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G005082P01LogUp - q11EdgeS000G005082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134282155326 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (567141077663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1134282155326 : Int) = (1 : Int) * 1099511627776 * (567141077663 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G005082P01LogUp - q11EdgeS000G005082P01LogDown) / q11EdgeS000G005082P01LogDown) = N3.frac (1) (1134282155326) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((105045434387419166831713470493842236496060307954810086766764413135471407265683331077470119490181558254208463573308621050625564333800 : Int) * 2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 - (13254296948830141781743404438861503997584485424901395628003314398482196839203296182061248532600121189032869944620357453823089599609375 : Int) * 3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551) * (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 : Int) = (65504043889343055453962670704084539547853385304723173267379234314773430548786496881869384125698751576839735182781607523913581729909089909131866545979885025 : Int) * 3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551 * 2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogP6) / ((1 : Rat) - (q11EdgeS000G005082P01LogY ^ 2))))) = N3.frac (65504043889343055453962670704084539547853385304723173267379234314773430548786496881869384125698751576839735182781607523913581729909089909131866545979885025) (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G005082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1003240200853468812665471502864353992516435267344441760112932173465211561997714687105883687628080760322432964390354838346714221125947331372273795334144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((65504043889343055453962670704084539547853385304723173267379234314773430548786496881869384125698751576839735182781607523913581729909089909131866545979885025 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888) * (1003240200853468812665471502864353992516435267344441760112932173465211561997714687105883687628080760322432964390354838346714221125947331372273795334144000000000000000000000 : Int) = (1422020995430957408771704122608743581552674000008601966662680532469317281079428700562552453244427125196318749185724200137734098113626978005244397411317440806916309065371221 : Int) * 2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogP6) / ((1 : Rat) - (q11EdgeS000G005082P01LogY ^ 2))))) + ((q11EdgeS000G005082P01LogK : Rat) * L2.lo)) = N3.frac (1422020995430957408771704122608743581552674000008601966662680532469317281079428700562552453244427125196318749185724200137734098113626978005244397411317440806916309065371221) (1003240200853468812665471502864353992516435267344441760112932173465211561997714687105883687628080760322432964390354838346714221125947331372273795334144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((105045434387419166831713470493842236496060307954810086766764413135471407265683331077470119490181558254208463573308621050625564333800 : Int) * 2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 + (13254296948830141781743404438861503997584485424901395628003314398482196839203296182061248532600121189032869944620357453823089599609375 : Int) * 3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551) * (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 : Int) = (65504043889343055453989179297982199831416872113600896275374403285623233340042503510666348519377158169203857679846807766291647469798330624039512725179103775 : Int) * 3373990883124562814860277892834838733287080497320853641762764279849020080355612077142999230994261360890868303360398480454988494819551 * 2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogP6) / ((1 : Rat) - (q11EdgeS000G005082P01LogY ^ 2))))) = N3.frac (65504043889343055453989179297982199831416872113600896275374403285623233340042503510666348519377158169203857679846807766291647469798330624039512725179103775) (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134282155326 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((65504043889343055453989179297982199831416872113600896275374403285623233340042503510666348519377158169203857679846807766291647469798330624039512725179103775 : Int) * 1134282155326 + (1 : Int) * 2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888) * (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 : Int) = (65504043891197926557992015212749892165394142524980362171734400982925450603723595742701503197315309953200465949760757563152565021808861284558711056878828063 : Int) * 2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 * 1134282155326 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogP6) / ((1 : Rat) - (q11EdgeS000G005082P01LogY ^ 2))))) + ((q11EdgeS000G005082P01LogUp - q11EdgeS000G005082P01LogDown) / q11EdgeS000G005082P01LogDown)) = N3.frac (65504043891197926557992015212749892165394142524980362171734400982925450603723595742701503197315309953200465949760757563152565021808861284558711056878828063) (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G005082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1003240200853468812665471502864353992516435267344441760112932173465211561997714687105883687628080760322432964390354838346714221125947331372273795334144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((65504043891197926557992015212749892165394142524980362171734400982925450603723595742701503197315309953200465949760757563152565021808861284558711056878828063 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888) * (1003240200853468812665471502864353992516435267344441760112932173465211561997714687105883687628080760322432964390354838346714221125947331372273795334144000000000000000000000 : Int) = (1422020995431841880239789048687571372896543588386844058944299995996861246184078154072706199747756316918877575222908133245387909169847077566613254487687865284381010464633259 : Int) * 2103947193700253827419018893174985704113827253781930726104355933446915357666631351493478187276604822671710936137161429948488422262722697882026734432590757888 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogP6) / ((1 : Rat) - (q11EdgeS000G005082P01LogY ^ 2))))) + ((q11EdgeS000G005082P01LogUp - q11EdgeS000G005082P01LogDown) / q11EdgeS000G005082P01LogDown)) + ((q11EdgeS000G005082P01LogK : Rat) * L2.hi)) = N3.frac (1422020995431841880239789048687571372896543588386844058944299995996861246184078154072706199747756316918877575222908133245387909169847077566613254487687865284381010464633259) (1003240200853468812665471502864353992516435267344441760112932173465211561997714687105883687628080760322432964390354838346714221125947331372273795334144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1003240200853468812665471502864353992516435267344441760112932173465211561997714687105883687628080760322432964390354838346714221125947331372273795334144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558478834966 : Int) * 1003240200853468812665471502864353992516435267344441760112932173465211561997714687105883687628080760322432964390354838346714221125947331372273795334144000000000000000000000 ≤ (1422020995430957408771704122608743581552674000008601966662680532469317281079428700562552453244427125196318749185724200137734098113626978005244397411317440806916309065371221 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 769925098004087739877996735948077176610647430917776274564330222137711788419702997647029571347766622429916920907180702662787843676010275694012145391973899468216395414634496 rfl
  have hInt114 : (1422020995430957408771704122608743581552674000008601966662680532469317281079428700562552453244427125196318749185724200137734098113626978005244397411317440806916309065371221 : Int) * 1099511627776 < ((1558478834966 : Int)+1) * 1003240200853468812665471502864353992516435267344441760112932173465211561997714687105883687628080760322432964390354838346714221125947331372273795334144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233315102849381072787474766916276815905787836426665485548601951327499773578011689458854116280314137892516043483174135683926377449937055678261649942170100531783604585365503 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogP6) / ((1 : Rat) - (q11EdgeS000G005082P01LogY ^ 2))))) + ((q11EdgeS000G005082P01LogK : Rat) * L2.lo))) = N3.frac (1558478834966) 1099511627776 := root129_rdn_cert (1558478834966 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1003240200853468812665471502864353992516435267344441760112932173465211561997714687105883687628080760322432964390354838346714221125947331372273795334144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558478834968 : Int)-1) * 1003240200853468812665471502864353992516435267344441760112932173465211561997714687105883687628080760322432964390354838346714221125947331372273795334144000000000000000000000 < (1422020995431841880239789048687571372896543588386844058944299995996861246184078154072706199747756316918877575222908133245387909169847077566613254487687865284381010464633259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739171560746104433553102983568656860518267029536756663025126132290963041239971072441493677768726058167201750827165903030581140999518595114480113219117964552604681957801983 rfl
  have hInt118 : (1422020995431841880239789048687571372896543588386844058944299995996861246184078154072706199747756316918877575222908133245387909169847077566613254487687865284381010464633259 : Int) * 1099511627776 ≤ (1558478834968 : Int) * 1003240200853468812665471502864353992516435267344441760112932173465211561997714687105883687628080760322432964390354838346714221125947331372273795334144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264068640107364379112368519295697131998168237807685097087806041174248520757743614664390009859354702155231213563188935316133080126428736257793682115026035447395318042198016 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogP6) / ((1 : Rat) - (q11EdgeS000G005082P01LogY ^ 2))))) + ((q11EdgeS000G005082P01LogUp - q11EdgeS000G005082P01LogDown) / q11EdgeS000G005082P01LogDown)) + ((q11EdgeS000G005082P01LogK : Rat) * L2.hi))) = N3.frac (1558478834968) 1099511627776 := root129_rup_cert (1558478834968 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G005082P01LogPositive.lo = N3.frac (779239417483) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G005082P01LogPositive.hi = N3.frac (194809854371) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558478834966 : Int) * 549755813888 = (779239417483 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogP6) / ((1 : Rat) - (q11EdgeS000G005082P01LogY ^ 2))))) + ((q11EdgeS000G005082P01LogK : Rat) * L2.lo))) = q11EdgeS000G005082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558478834968 : Int) * 137438953472 = (194809854371 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G005082P01LogY * q11EdgeS000G005082P01LogP6) / ((1 : Rat) - (q11EdgeS000G005082P01LogY ^ 2))))) + ((q11EdgeS000G005082P01LogUp - q11EdgeS000G005082P01LogDown) / q11EdgeS000G005082P01LogDown)) + ((q11EdgeS000G005082P01LogK : Rat) * L2.hi))) = q11EdgeS000G005082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G005082P01LogValue : QI := ⟨((779239417483 : Rat) / 549755813888), ((194809854371 : Rat) / 137438953472)⟩
theorem q11EdgeS000G005082P01LogValue_exact : logI q11EdgeS000G005082P01LogArgument = q11EdgeS000G005082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G005082P01LogArgument q11EdgeS000G005082P01LogK q11EdgeS000G005082P01LogPositive q11EdgeS000G005082P01LogValue q11EdgeS000G005082P01LogK_exact q11EdgeS000G005082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P01LogArgument = N3.frac (6296754928222752162944796904947517209809) (1525933214307723392215291628458506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1525933214307723392215291628458506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1525933214307723392215291628458506249999 rfl
  have hInt7 : (0 : Int) * 1525933214307723392215291628458506250000 < (6296754928222752162944796904947517209809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6296754928222752162944796904947517209808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G005082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P01LogPositive.lo = N3.frac (779239417483) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G005082P01LogPositive.hi = N3.frac (194809854371) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G005082P01LogValue.lo = N3.frac (779239417483) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G005082P01LogValue.hi = N3.frac (194809854371) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (779239417483 : Int) * 549755813888 = (779239417483 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G005082P01LogPositive.lo = q11EdgeS000G005082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (194809854371 : Int) * 137438953472 = (194809854371 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G005082P01LogPositive.hi = q11EdgeS000G005082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G005082P01AtanMagnitude : Rat := ((79351197414071915447 : Rat) / 377355503125000000)
def q11EdgeS000G005082P01AtanReduced : Rat := ((377355503125000000 : Rat) / 79351197414071915447)
def q11EdgeS000G005082P01AtanRatio : Rat := ((377355503125000000 : Rat) / 79351197414071915447)
def q11EdgeS000G005082P01AtanDown : Rat := ((326796237 : Rat) / 68719476736)
def q11EdgeS000G005082P01AtanUp : Rat := ((5228739793 : Rat) / 1099511627776)
def q11EdgeS000G005082P01AtanIndex : Nat := 0
theorem q11EdgeS000G005082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G005082P01AtanArgument = q11EdgeS000G005082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G005082P01AtanArgument = N3.frac (79351197414071915447) (377355503125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (377355503125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377355503124999999 rfl
  have hInt5 : (0 : Int) * 377355503125000000 ≤ (79351197414071915447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79351197414071915447 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G005082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G005082P01AtanMagnitude = N3.frac (79351197414071915447) (377355503125000000) := rfl
  have hInt8 : (377355503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (377355503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79351197414071915447 : Int) * 377355503125000000 = (79351197414071915447 : Int) * 377355503125000000 := rfl
  have hBridge11 : q11EdgeS000G005082P01AtanArgument = q11EdgeS000G005082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G005082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G005082P01AtanMagnitude = q11EdgeS000G005082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G005082P01AtanMagnitude = N3.frac (79351197414071915447) (377355503125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (377355503125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377355503124999999 rfl
  have hInt5 : (1 : Int) * 377355503125000000 < (79351197414071915447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78973841910946915446 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G005082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (377355503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79351197414071915447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79351197414071915447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 377355503125000000 * (79351197414071915447 : Int) = (377355503125000000 : Int) * 1 * (79351197414071915447 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G005082P01AtanMagnitude) = N3.frac (377355503125000000) (79351197414071915447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G005082P01AtanReduced = N3.frac (377355503125000000) (79351197414071915447) := rfl
  have hInt14 : (79351197414071915447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79351197414071915447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (377355503125000000 : Int) * 79351197414071915447 = (377355503125000000 : Int) * 79351197414071915447 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G005082P01AtanMagnitude) = q11EdgeS000G005082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G005082P01AtanIndex_exact : atIdx q11EdgeS000G005082P01AtanReduced = q11EdgeS000G005082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G005082P01AtanReduced = N3.frac (377355503125000000) (79351197414071915447) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (79351197414071915447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79351197414071915446 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (377355503125000000 : Int) * 8 < (1 : Int) * 79351197414071915447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76332353389071915446 rfl
  have hBridge13 : q11EdgeS000G005082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G005082P01AtanIndex]
theorem q11EdgeS000G005082P01AtanRatio_exact : (q11EdgeS000G005082P01AtanReduced - (q11EdgeS000G005082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G005082P01AtanReduced * ((q11EdgeS000G005082P01AtanIndex : Rat) / 4)) = q11EdgeS000G005082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G005082P01AtanReduced = N3.frac (377355503125000000) (79351197414071915447) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G005082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G005082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G005082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G005082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79351197414071915447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79351197414071915447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((377355503125000000 : Int) * 1 - (0 : Int) * 79351197414071915447) * (79351197414071915447 : Int) = (377355503125000000 : Int) * 79351197414071915447 * 1 := rfl
  have hBridge16 : (q11EdgeS000G005082P01AtanReduced - ((q11EdgeS000G005082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (377355503125000000) (79351197414071915447) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79351197414071915447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (377355503125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79351197414071915447 * 1 := rfl
  have hBridge22 : (q11EdgeS000G005082P01AtanReduced * ((q11EdgeS000G005082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G005082P01AtanReduced * ((q11EdgeS000G005082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79351197414071915447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79351197414071915447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (377355503125000000 : Int) * 1 * (79351197414071915447 : Int) = (377355503125000000 : Int) * 79351197414071915447 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P01AtanReduced - ((q11EdgeS000G005082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P01AtanReduced * ((q11EdgeS000G005082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (377355503125000000) (79351197414071915447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G005082P01AtanRatio = N3.frac (377355503125000000) (79351197414071915447) := rfl
  have hInt35 : (79351197414071915447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (79351197414071915447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (377355503125000000 : Int) * 79351197414071915447 = (377355503125000000 : Int) * 79351197414071915447 := rfl
  have hBridge38 : ((q11EdgeS000G005082P01AtanReduced - ((q11EdgeS000G005082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G005082P01AtanReduced * ((q11EdgeS000G005082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G005082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G005082P01AtanDown_exact : rdn q11EdgeS000G005082P01AtanRatio = q11EdgeS000G005082P01AtanDown := by
  have hBridge1 : q11EdgeS000G005082P01AtanRatio = N3.frac (377355503125000000) (79351197414071915447) := rfl
  have hInt2 : 0 < (79351197414071915447 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (5228739792 : Int) * 79351197414071915447 ≤ (377355503125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29394879752611632976 rfl
  have hInt4 : (377355503125000000 : Int) * 1099511627776 < ((5228739792 : Int)+1) * 79351197414071915447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49956317661460282470 rfl
  have hBridge5 : (rdn q11EdgeS000G005082P01AtanRatio) = N3.frac (5228739792) 1099511627776 := root129_rdn_cert (5228739792 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5228739792 : Int) * 68719476736 = (326796237 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G005082P01AtanRatio) = q11EdgeS000G005082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G005082P01AtanUp_exact : rup q11EdgeS000G005082P01AtanRatio = q11EdgeS000G005082P01AtanUp := by
  have hBridge1 : q11EdgeS000G005082P01AtanRatio = N3.frac (377355503125000000) (79351197414071915447) := rfl
  have hInt2 : 0 < (79351197414071915447 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((5228739793 : Int)-1) * 79351197414071915447 < (377355503125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29394879752611632975 rfl
  have hInt4 : (377355503125000000 : Int) * 1099511627776 ≤ (5228739793 : Int) * 79351197414071915447 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49956317661460282471 rfl
  have hBridge5 : (rup q11EdgeS000G005082P01AtanRatio) = N3.frac (5228739793) 1099511627776 := root129_rup_cert (5228739793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G005082P01AtanUp = N3.frac (5228739793) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5228739793 : Int) * 1099511627776 = (5228739793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G005082P01AtanRatio) = q11EdgeS000G005082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G005082P01AtanH0 : Rat := ((904182078417433155780298270836981831269609457044623133847125728021837800843578462484734315337163598525000675077 : Rat) / (385 * 2 ^ 360))
def q11EdgeS000G005082P01AtanH1 : Rat := ((191466848023897110950789023486329237079785286973046528540727018776655995398018791898096521 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS000G005082P01AtanH2 : Rat := ((8108915471380952184630509869467000551458237696489794816230673633077 : Rat) / (385 * 2 ^ 216))
def q11EdgeS000G005082P01AtanH3 : Rat := ((245303882450484127319579789413702512186083831 : Rat) / (77 * 2 ^ 144))
def q11EdgeS000G005082P01AtanH4 : Rat := ((51945070149541441109135 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G005082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G005082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G005082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G005082P01AtanP1 : Rat := ((106795780517360169 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G005082P01AtanP2 : Rat := ((11405338736312165846235184467708561 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G005082P01AtanP3 : Rat := ((1218042052409340051158755147637083634632456161706809 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G005082P01AtanP4 : Rat := ((130081751690022792132342185866879712696949708985866571171746032690721 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G005082P01AtanP5 : Rat := ((13892182202801419341717574317998818729564947455483976669640879395976103455330941291849 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G005082P01AtanP6 : Rat := ((1483626441437557495925949473069524884732426223895513077981410181576659363483577837008721334900076962481 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G005082P01AtanH6_exact : hsum (-q11EdgeS000G005082P01AtanDown ^ 2) 6 0 = q11EdgeS000G005082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (326796237 : Int) * (326796237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01AtanDown ^ 2) = (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) := pow_two q11EdgeS000G005082P01AtanDown
  have hBridge8 : (q11EdgeS000G005082P01AtanDown ^ 2) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P01AtanDown ^ 2)) = N3.frac (-106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G005082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G005082P01AtanH5_exact : hsum (-q11EdgeS000G005082P01AtanDown ^ 2) 5 1 = q11EdgeS000G005082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (326796237 : Int) * (326796237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01AtanDown ^ 2) = (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) := pow_two q11EdgeS000G005082P01AtanDown
  have hBridge8 : (q11EdgeS000G005082P01AtanDown ^ 2) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P01AtanDown ^ 2)) = N3.frac (-106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-106795780517360169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH6)) = q11EdgeS000G005082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P01AtanDown ^ 2) 5 0 q11EdgeS000G005082P01AtanH6 q11EdgeS000G005082P01AtanH5 q11EdgeS000G005082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eaaf595307feac78 : q11EdgeS000G005082P01AtanH4 = N3.frac (51945070149541441109135) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanH4_exact : hsum (-q11EdgeS000G005082P01AtanDown ^ 2) 4 2 = q11EdgeS000G005082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (326796237 : Int) * (326796237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01AtanDown ^ 2) = (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) := pow_two q11EdgeS000G005082P01AtanDown
  have hBridge8 : (q11EdgeS000G005082P01AtanDown ^ 2) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P01AtanDown ^ 2)) = N3.frac (-106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P01AtanH4 = N3.frac (51945070149541441109135) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_eaaf595307feac78
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-106795780517360169 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-106795780517360169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH5) = N3.frac (-106795780517360169) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-106795780517360169 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51945070149541441109135 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH5)) = N3.frac (51945070149541441109135) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51945070149541441109135 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51945070149541441109135 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH5)) = q11EdgeS000G005082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P01AtanDown ^ 2) 4 1 q11EdgeS000G005082P01AtanH5 q11EdgeS000G005082P01AtanH4 q11EdgeS000G005082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6993766dd4dd0624 : q11EdgeS000G005082P01AtanH3 = N3.frac (245303882450484127319579789413702512186083831) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanH3_exact : hsum (-q11EdgeS000G005082P01AtanDown ^ 2) 3 3 = q11EdgeS000G005082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (326796237 : Int) * (326796237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01AtanDown ^ 2) = (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) := pow_two q11EdgeS000G005082P01AtanDown
  have hBridge8 : (q11EdgeS000G005082P01AtanDown ^ 2) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P01AtanDown ^ 2)) = N3.frac (-106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P01AtanH3 = N3.frac (245303882450484127319579789413702512186083831) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6993766dd4dd0624
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P01AtanH4 = N3.frac (51945070149541441109135) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_eaaf595307feac78
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-106795780517360169 : Int) * (51945070149541441109135 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-616390478961033901873083632780625671535 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH4) = N3.frac (-616390478961033901873083632780625671535) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-616390478961033901873083632780625671535 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245303882450484127319579789413702512186083831 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH4)) = N3.frac (245303882450484127319579789413702512186083831) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245303882450484127319579789413702512186083831 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245303882450484127319579789413702512186083831 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH4)) = q11EdgeS000G005082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P01AtanDown ^ 2) 3 2 q11EdgeS000G005082P01AtanH4 q11EdgeS000G005082P01AtanH3 q11EdgeS000G005082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e127428254e37168 : q11EdgeS000G005082P01AtanH2 = N3.frac (8108915471380952184630509869467000551458237696489794816230673633077) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanH2_exact : hsum (-q11EdgeS000G005082P01AtanDown ^ 2) 2 4 = q11EdgeS000G005082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (326796237 : Int) * (326796237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01AtanDown ^ 2) = (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) := pow_two q11EdgeS000G005082P01AtanDown
  have hBridge8 : (q11EdgeS000G005082P01AtanDown ^ 2) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P01AtanDown ^ 2)) = N3.frac (-106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P01AtanH2 = N3.frac (8108915471380952184630509869467000551458237696489794816230673633077) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e127428254e37168
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P01AtanH3 = N3.frac (245303882450484127319579789413702512186083831) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6993766dd4dd0624
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-106795780517360169 : Int) * (245303882450484127319579789413702512186083831 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-26197419590238221835652435124547419336929870497350070254327439 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH3) = N3.frac (-26197419590238221835652435124547419336929870497350070254327439) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-26197419590238221835652435124547419336929870497350070254327439 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8108915471380952184630509869467000551458237696489794816230673633077 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH3)) = N3.frac (8108915471380952184630509869467000551458237696489794816230673633077) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8108915471380952184630509869467000551458237696489794816230673633077 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8108915471380952184630509869467000551458237696489794816230673633077 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH3)) = q11EdgeS000G005082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P01AtanDown ^ 2) 2 3 q11EdgeS000G005082P01AtanH3 q11EdgeS000G005082P01AtanH2 q11EdgeS000G005082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_47cef495cde1d2e0 : q11EdgeS000G005082P01AtanH1 = N3.frac (191466848023897110950789023486329237079785286973046528540727018776655995398018791898096521) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanH1_exact : hsum (-q11EdgeS000G005082P01AtanDown ^ 2) 1 5 = q11EdgeS000G005082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (326796237 : Int) * (326796237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01AtanDown ^ 2) = (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) := pow_two q11EdgeS000G005082P01AtanDown
  have hBridge8 : (q11EdgeS000G005082P01AtanDown ^ 2) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P01AtanDown ^ 2)) = N3.frac (-106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P01AtanH1 = N3.frac (191466848023897110950789023486329237079785286973046528540727018776655995398018791898096521) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_47cef495cde1d2e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P01AtanH2 = N3.frac (8108915471380952184630509869467000551458237696489794816230673633077) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_e127428254e37168
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-106795780517360169 : Int) * (8108915471380952184630509869467000551458237696489794816230673633077 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-865997956915426344380683398928786296777027977447557950537442403470317268852560710013 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH2) = N3.frac (-865997956915426344380683398928786296777027977447557950537442403470317268852560710013) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-865997956915426344380683398928786296777027977447557950537442403470317268852560710013 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191466848023897110950789023486329237079785286973046528540727018776655995398018791898096521 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH2)) = N3.frac (191466848023897110950789023486329237079785286973046528540727018776655995398018791898096521) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191466848023897110950789023486329237079785286973046528540727018776655995398018791898096521 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191466848023897110950789023486329237079785286973046528540727018776655995398018791898096521 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH2)) = q11EdgeS000G005082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P01AtanDown ^ 2) 1 4 q11EdgeS000G005082P01AtanH2 q11EdgeS000G005082P01AtanH1 q11EdgeS000G005082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6773a4c05e18bd1c : q11EdgeS000G005082P01AtanH0 = N3.frac (904182078417433155780298270836981831269609457044623133847125728021837800843578462484734315337163598525000675077) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanH0_exact : hsum (-q11EdgeS000G005082P01AtanDown ^ 2) 0 6 = q11EdgeS000G005082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (326796237 : Int) * (326796237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G005082P01AtanDown ^ 2) = (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) := pow_two q11EdgeS000G005082P01AtanDown
  have hBridge8 : (q11EdgeS000G005082P01AtanDown ^ 2) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G005082P01AtanDown ^ 2)) = N3.frac (-106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G005082P01AtanH0 = N3.frac (904182078417433155780298270836981831269609457044623133847125728021837800843578462484734315337163598525000675077) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6773a4c05e18bd1c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G005082P01AtanH1 = N3.frac (191466848023897110950789023486329237079785286973046528540727018776655995398018791898096521) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_47cef495cde1d2e0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-106795780517360169 : Int) * (191466848023897110950789023486329237079785286973046528540727018776655995398018791898096521 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-6815950492636957151758926912924270028324285080016375181296018062673825545788248789799040972352142294290683 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH1) = N3.frac (-6815950492636957151758926912924270028324285080016375181296018062673825545788248789799040972352142294290683) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-6815950492636957151758926912924270028324285080016375181296018062673825545788248789799040972352142294290683 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (904182078417433155780298270836981831269609457044623133847125728021837800843578462484734315337163598525000675077 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH1)) = N3.frac (904182078417433155780298270836981831269609457044623133847125728021837800843578462484734315337163598525000675077) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (904182078417433155780298270836981831269609457044623133847125728021837800843578462484734315337163598525000675077 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (904182078417433155780298270836981831269609457044623133847125728021837800843578462484734315337163598525000675077 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G005082P01AtanDown ^ 2)) * q11EdgeS000G005082P01AtanH1)) = q11EdgeS000G005082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G005082P01AtanDown ^ 2) 0 5 q11EdgeS000G005082P01AtanH1 q11EdgeS000G005082P01AtanH0 q11EdgeS000G005082P01AtanH1_exact hBridge33
theorem q11EdgeS000G005082P01AtanP0_exact : (q11EdgeS000G005082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G005082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G005082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G005082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d75e86779249a17d : q11EdgeS000G005082P01AtanP1 = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanP1_exact : (q11EdgeS000G005082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G005082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G005082P01AtanP1 = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d75e86779249a17d
  have hBridge2 : q11EdgeS000G005082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (326796237 : Int) * (326796237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P01AtanDown ^ 2) = (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) := pow_two q11EdgeS000G005082P01AtanDown
  have hBridge10 : (q11EdgeS000G005082P01AtanDown ^ 2) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (106795780517360169 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P01AtanP0 * (q11EdgeS000G005082P01AtanDown ^ 2)) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106795780517360169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (106795780517360169 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P01AtanP0 * (q11EdgeS000G005082P01AtanDown ^ 2)) = q11EdgeS000G005082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P01AtanDown ^ 2) 0 q11EdgeS000G005082P01AtanP0 q11EdgeS000G005082P01AtanP1 q11EdgeS000G005082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0b6c2e6328b51155 : q11EdgeS000G005082P01AtanP2 = N3.frac (11405338736312165846235184467708561) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanP2_exact : (q11EdgeS000G005082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G005082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G005082P01AtanP2 = N3.frac (11405338736312165846235184467708561) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0b6c2e6328b51155
  have hBridge2 : q11EdgeS000G005082P01AtanP1 = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_d75e86779249a17d
  have hBridge3 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (326796237 : Int) * (326796237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P01AtanDown ^ 2) = (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) := pow_two q11EdgeS000G005082P01AtanDown
  have hBridge10 : (q11EdgeS000G005082P01AtanDown ^ 2) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106795780517360169 : Int) * (106795780517360169 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (11405338736312165846235184467708561 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P01AtanP1 * (q11EdgeS000G005082P01AtanDown ^ 2)) = N3.frac (11405338736312165846235184467708561) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11405338736312165846235184467708561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (11405338736312165846235184467708561 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P01AtanP1 * (q11EdgeS000G005082P01AtanDown ^ 2)) = q11EdgeS000G005082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P01AtanDown ^ 2) 1 q11EdgeS000G005082P01AtanP1 q11EdgeS000G005082P01AtanP2 q11EdgeS000G005082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7534dba54ee2aa9e : q11EdgeS000G005082P01AtanP3 = N3.frac (1218042052409340051158755147637083634632456161706809) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanP3_exact : (q11EdgeS000G005082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G005082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G005082P01AtanP3 = N3.frac (1218042052409340051158755147637083634632456161706809) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7534dba54ee2aa9e
  have hBridge2 : q11EdgeS000G005082P01AtanP2 = N3.frac (11405338736312165846235184467708561) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_0b6c2e6328b51155
  have hBridge3 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (326796237 : Int) * (326796237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P01AtanDown ^ 2) = (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) := pow_two q11EdgeS000G005082P01AtanDown
  have hBridge10 : (q11EdgeS000G005082P01AtanDown ^ 2) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11405338736312165846235184467708561 : Int) * (106795780517360169 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (1218042052409340051158755147637083634632456161706809 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P01AtanP2 * (q11EdgeS000G005082P01AtanDown ^ 2)) = N3.frac (1218042052409340051158755147637083634632456161706809) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1218042052409340051158755147637083634632456161706809 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (1218042052409340051158755147637083634632456161706809 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P01AtanP2 * (q11EdgeS000G005082P01AtanDown ^ 2)) = q11EdgeS000G005082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P01AtanDown ^ 2) 2 q11EdgeS000G005082P01AtanP2 q11EdgeS000G005082P01AtanP3 q11EdgeS000G005082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c3dc0a91e4c00f3c : q11EdgeS000G005082P01AtanP4 = N3.frac (130081751690022792132342185866879712696949708985866571171746032690721) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanP4_exact : (q11EdgeS000G005082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G005082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G005082P01AtanP4 = N3.frac (130081751690022792132342185866879712696949708985866571171746032690721) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c3dc0a91e4c00f3c
  have hBridge2 : q11EdgeS000G005082P01AtanP3 = N3.frac (1218042052409340051158755147637083634632456161706809) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_7534dba54ee2aa9e
  have hBridge3 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (326796237 : Int) * (326796237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P01AtanDown ^ 2) = (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) := pow_two q11EdgeS000G005082P01AtanDown
  have hBridge10 : (q11EdgeS000G005082P01AtanDown ^ 2) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1218042052409340051158755147637083634632456161706809 : Int) * (106795780517360169 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (130081751690022792132342185866879712696949708985866571171746032690721 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P01AtanP3 * (q11EdgeS000G005082P01AtanDown ^ 2)) = N3.frac (130081751690022792132342185866879712696949708985866571171746032690721) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130081751690022792132342185866879712696949708985866571171746032690721 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (130081751690022792132342185866879712696949708985866571171746032690721 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P01AtanP3 * (q11EdgeS000G005082P01AtanDown ^ 2)) = q11EdgeS000G005082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P01AtanDown ^ 2) 3 q11EdgeS000G005082P01AtanP3 q11EdgeS000G005082P01AtanP4 q11EdgeS000G005082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d740d960d4037da0 : q11EdgeS000G005082P01AtanP5 = N3.frac (13892182202801419341717574317998818729564947455483976669640879395976103455330941291849) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanP5_exact : (q11EdgeS000G005082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G005082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G005082P01AtanP5 = N3.frac (13892182202801419341717574317998818729564947455483976669640879395976103455330941291849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d740d960d4037da0
  have hBridge2 : q11EdgeS000G005082P01AtanP4 = N3.frac (130081751690022792132342185866879712696949708985866571171746032690721) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_c3dc0a91e4c00f3c
  have hBridge3 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (326796237 : Int) * (326796237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P01AtanDown ^ 2) = (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) := pow_two q11EdgeS000G005082P01AtanDown
  have hBridge10 : (q11EdgeS000G005082P01AtanDown ^ 2) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130081751690022792132342185866879712696949708985866571171746032690721 : Int) * (106795780517360169 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (13892182202801419341717574317998818729564947455483976669640879395976103455330941291849 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P01AtanP4 * (q11EdgeS000G005082P01AtanDown ^ 2)) = N3.frac (13892182202801419341717574317998818729564947455483976669640879395976103455330941291849) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13892182202801419341717574317998818729564947455483976669640879395976103455330941291849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (13892182202801419341717574317998818729564947455483976669640879395976103455330941291849 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P01AtanP4 * (q11EdgeS000G005082P01AtanDown ^ 2)) = q11EdgeS000G005082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P01AtanDown ^ 2) 4 q11EdgeS000G005082P01AtanP4 q11EdgeS000G005082P01AtanP5 q11EdgeS000G005082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c55669a8995b0b8a : q11EdgeS000G005082P01AtanP6 = N3.frac (1483626441437557495925949473069524884732426223895513077981410181576659363483577837008721334900076962481) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanP6_exact : (q11EdgeS000G005082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G005082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G005082P01AtanP6 = N3.frac (1483626441437557495925949473069524884732426223895513077981410181576659363483577837008721334900076962481) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c55669a8995b0b8a
  have hBridge2 : q11EdgeS000G005082P01AtanP5 = N3.frac (13892182202801419341717574317998818729564947455483976669640879395976103455330941291849) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d740d960d4037da0
  have hBridge3 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (326796237 : Int) * (326796237 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (106795780517360169 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G005082P01AtanDown ^ 2) = (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanDown) := pow_two q11EdgeS000G005082P01AtanDown
  have hBridge10 : (q11EdgeS000G005082P01AtanDown ^ 2) = N3.frac (106795780517360169) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13892182202801419341717574317998818729564947455483976669640879395976103455330941291849 : Int) * (106795780517360169 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (1483626441437557495925949473069524884732426223895513077981410181576659363483577837008721334900076962481 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G005082P01AtanP5 * (q11EdgeS000G005082P01AtanDown ^ 2)) = N3.frac (1483626441437557495925949473069524884732426223895513077981410181576659363483577837008721334900076962481) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1483626441437557495925949473069524884732426223895513077981410181576659363483577837008721334900076962481 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (1483626441437557495925949473069524884732426223895513077981410181576659363483577837008721334900076962481 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G005082P01AtanP5 * (q11EdgeS000G005082P01AtanDown ^ 2)) = q11EdgeS000G005082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G005082P01AtanDown ^ 2) 5 q11EdgeS000G005082P01AtanP5 q11EdgeS000G005082P01AtanP6 q11EdgeS000G005082P01AtanP5_exact hBridge19
def q11EdgeS000G005082P01AtanSeries : QI := ⟨((18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107 : Rat) / (5005 * 2 ^ 468)), ((18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G005082P01AtanShifted : QI := ⟨((18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107 : Rat) / (5005 * 2 ^ 468)), ((18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G005082P01AtanPositive : QI := ⟨((113939739383680269905413021682282809394006273776169382459103413702743039139679936668401976336672238496229597439238594136222681623959338730274271422733560415863 : Rat) / (95462799072265625 * 2 ^ 468)), ((113939739383746441608252708348554968060639726660762606974316367497634106164091528160384874516989895116079840640206325294289494253638094922893035161564014082441 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS000G005082P01AtanValue : QI := ⟨((1721880125801 : Rat) / 1099511627776), ((1721880125803 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2a690da6259c3bb4 : q11EdgeS000G005082P01AtanSeries.lo = N3.frac (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e8e8b25a934db015 : q11EdgeS000G005082P01AtanSeries.hi = N3.frac (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanSeries_exact : atser q11EdgeS000G005082P01AtanRatio = q11EdgeS000G005082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G005082P01AtanRatio q11EdgeS000G005082P01AtanDown q11EdgeS000G005082P01AtanUp q11EdgeS000G005082P01AtanH0 q11EdgeS000G005082P01AtanP6 q11EdgeS000G005082P01AtanSeries
    q11EdgeS000G005082P01AtanDown_exact q11EdgeS000G005082P01AtanUp_exact q11EdgeS000G005082P01AtanH0_exact q11EdgeS000G005082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P01AtanDown = N3.frac (326796237) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G005082P01AtanUp = N3.frac (5228739793) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G005082P01AtanH0 = N3.frac (904182078417433155780298270836981831269609457044623133847125728021837800843578462484734315337163598525000675077) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6773a4c05e18bd1c
  have hBridge7 : q11EdgeS000G005082P01AtanP6 = N3.frac (1483626441437557495925949473069524884732426223895513077981410181576659363483577837008721334900076962481) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_c55669a8995b0b8a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (326796237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 326796237 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G005082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (326796237 : Int) * (904182078417433155780298270836981831269609457044623133847125728021837800843578462484734315337163598525000675077 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (295483300789656070508036273647132502896277303021795981224388021183422047140036867154256844196956450251348971037623285249 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanH0) = N3.frac (295483300789656070508036273647132502896277303021795981224388021183422047140036867154256844196956450251348971037623285249) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (326796237 : Int) * (1483626441437557495925949473069524884732426223895513077981410181576659363483577837008721334900076962481 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (484843538175494660139743118451253571708415641849173155068612403292739007017248448431049468426961922349180983997 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanP6) = N3.frac (484843538175494660139743118451253571708415641849173155068612403292739007017248448431049468426961922349180983997) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (484843538175494660139743118451253571708415641849173155068612403292739007017248448431049468426961922349180983997 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (484843538175494660139743118451253571708415641849173155068612403292739007017248448431049468426961922349180983997 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanP6) / (13 : Rat)) = N3.frac (484843538175494660139743118451253571708415641849173155068612403292739007017248448431049468426961922349180983997) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((295483300789656070508036273647132502896277303021795981224388021183422047140036867154256844196956450251348971037623285249 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (484843538175494660139743118451253571708415641849173155068612403292739007017248448431049468426961922349180983997 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanH0) - ((q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanP6) / (13 : Rat))) = N3.frac (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((295483300789656070508036273647132502896277303021795981224388021183422047140036867154256844196956450251348971037623285249 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (484843538175494660139743118451253571708415641849173155068612403292739007017248448431049468426961922349180983997 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (18139945666657900773139388421017807344624828627056313027316735747982177282588509799687072866438014766430887788109666161771901470170492883252797 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanH0) + ((q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanP6) / (13 : Rat))) = N3.frac (18139945666657900773139388421017807344624828627056313027316735747982177282588509799687072866438014766430887788109666161771901470170492883252797) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5228739793 : Int) * 68719476736 - (326796237 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G005082P01AtanUp - q11EdgeS000G005082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((18139945666657900773139388421017807344624828627056313027316735747982177282588509799687072866438014766430887788109666161771901470170492883252797 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanH0) + ((q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P01AtanUp - q11EdgeS000G005082P01AtanDown)) = N3.frac (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G005082P01AtanSeries.lo = N3.frac (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a690da6259c3bb4
  have hBridge52 : q11EdgeS000G005082P01AtanSeries.hi = N3.frac (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e8e8b25a934db015
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanH0) - ((q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanP6) / (13 : Rat))) = q11EdgeS000G005082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanH0) + ((q11EdgeS000G005082P01AtanDown * q11EdgeS000G005082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G005082P01AtanUp - q11EdgeS000G005082P01AtanDown)) = q11EdgeS000G005082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9295fd1580845885 : q11EdgeS000G005082P01AtanShifted.lo = N3.frac (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_766b1981e3a51e64 : q11EdgeS000G005082P01AtanShifted.hi = N3.frac (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanShifted_exact : atanS q11EdgeS000G005082P01AtanReduced = q11EdgeS000G005082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G005082P01AtanReduced q11EdgeS000G005082P01AtanRatio q11EdgeS000G005082P01AtanIndex q11EdgeS000G005082P01AtanSeries q11EdgeS000G005082P01AtanShifted
    q11EdgeS000G005082P01AtanIndex_exact q11EdgeS000G005082P01AtanRatio_exact q11EdgeS000G005082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P01AtanSeries.lo = N3.frac (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_2a690da6259c3bb4
  have hBridge5 : q11EdgeS000G005082P01AtanSeries.hi = N3.frac (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e8e8b25a934db015
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G005082P01AtanSeries.lo) = N3.frac (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G005082P01AtanSeries.hi) = N3.frac (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G005082P01AtanShifted.lo = N3.frac (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9295fd1580845885
  have hBridge17 : q11EdgeS000G005082P01AtanShifted.hi = N3.frac (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_766b1981e3a51e64
  have hInt18 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G005082P01AtanSeries.lo) = q11EdgeS000G005082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G005082P01AtanSeries.hi) = q11EdgeS000G005082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G005082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c22c50c3efb91602 : q11EdgeS000G005082P01AtanPositive.lo = N3.frac (113939739383680269905413021682282809394006273776169382459103413702743039139679936668401976336672238496229597439238594136222681623959338730274271422733560415863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7bb0f488943f019 : q11EdgeS000G005082P01AtanPositive.hi = N3.frac (113939739383746441608252708348554968060639726660762606974316367497634106164091528160384874516989895116079840640206325294289494253638094922893035161564014082441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G005082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G005082P01AtanPositive_exact : atanP q11EdgeS000G005082P01AtanMagnitude = q11EdgeS000G005082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G005082P01AtanMagnitude q11EdgeS000G005082P01AtanReduced q11EdgeS000G005082P01AtanShifted q11EdgeS000G005082P01AtanPositive
    q11EdgeS000G005082P01AtanReduced_exact q11EdgeS000G005082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P01AtanMagnitude = N3.frac (79351197414071915447) (377355503125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (377355503125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377355503124999999 rfl
  have hInt7 : (1 : Int) * 377355503125000000 < (79351197414071915447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78973841910946915446 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G005082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G005082P01AtanShifted.lo = N3.frac (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9295fd1580845885
  have hBridge24 : q11EdgeS000G005082P01AtanShifted.hi = N3.frac (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_766b1981e3a51e64
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (18139945670127203727908058014065298092533862110981154917880726237664239857832554711078861927266782742068692435204026914487357689421496798230077 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (113939739383680269905413021682282809394006273776169382459103413702743039139679936668401976336672238496229597439238594136222681623959338730274271422733560415863 : Int) * 100000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P01AtanShifted.hi) = N3.frac (113939739383680269905413021682282809394006273776169382459103413702743039139679936668401976336672238496229597439238594136222681623959338730274271422733560415863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (18139945666657900773139388420644477820229697738748710826109270497766697238364646470284241315902605731027606482817758071083140789961623525575107 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (113939739383746441608252708348554968060639726660762606974316367497634106164091528160384874516989895116079840640206325294289494253638094922893035161564014082441 : Int) * 200000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P01AtanShifted.lo) = N3.frac (113939739383746441608252708348554968060639726660762606974316367497634106164091528160384874516989895116079840640206325294289494253638094922893035161564014082441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G005082P01AtanPositive.lo = N3.frac (113939739383680269905413021682282809394006273776169382459103413702743039139679936668401976336672238496229597439238594136222681623959338730274271422733560415863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c22c50c3efb91602
  have hBridge46 : q11EdgeS000G005082P01AtanPositive.hi = N3.frac (113939739383746441608252708348554968060639726660762606974316367497634106164091528160384874516989895116079840640206325294289494253638094922893035161564014082441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d7bb0f488943f019
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (113939739383680269905413021682282809394006273776169382459103413702743039139679936668401976336672238496229597439238594136222681623959338730274271422733560415863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (113939739383680269905413021682282809394006273776169382459103413702743039139679936668401976336672238496229597439238594136222681623959338730274271422733560415863 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G005082P01AtanShifted.hi) = q11EdgeS000G005082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (113939739383746441608252708348554968060639726660762606974316367497634106164091528160384874516989895116079840640206325294289494253638094922893035161564014082441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (113939739383746441608252708348554968060639726660762606974316367497634106164091528160384874516989895116079840640206325294289494253638094922893035161564014082441 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G005082P01AtanShifted.lo) = q11EdgeS000G005082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G005082P01AtanValue_exact : atanI q11EdgeS000G005082P01AtanArgument = q11EdgeS000G005082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G005082P01AtanArgument q11EdgeS000G005082P01AtanMagnitude q11EdgeS000G005082P01AtanPositive q11EdgeS000G005082P01AtanValue
    q11EdgeS000G005082P01AtanMagnitude_exact q11EdgeS000G005082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P01AtanArgument = N3.frac (79351197414071915447) (377355503125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (377355503125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377355503124999999 rfl
  have hInt7 : (0 : Int) * 377355503125000000 ≤ (79351197414071915447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79351197414071915447 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G005082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G005082P01AtanPositive.lo = N3.frac (113939739383680269905413021682282809394006273776169382459103413702743039139679936668401976336672238496229597439238594136222681623959338730274271422733560415863) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c22c50c3efb91602
  have hBridge10 : q11EdgeS000G005082P01AtanPositive.hi = N3.frac (113939739383746441608252708348554968060639726660762606974316367497634106164091528160384874516989895116079840640206325294289494253638094922893035161564014082441) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_d7bb0f488943f019
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1721880125801 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (113939739383680269905413021682282809394006273776169382459103413702743039139679936668401976336672238496229597439238594136222681623959338730274271422733560415863 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4997997383414179673225122842370340084424635476052421566879134238665710858800070636250883074493329576780829046399748477906771561728003396616424389566621810688 rfl
  have hInt13 : (113939739383680269905413021682282809394006273776169382459103413702743039139679936668401976336672238496229597439238594136222681623959338730274271422733560415863 : Int) * 1099511627776 < ((1721880125801 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67758558918576070070762190327218913804374864728748116267298034699316281881351061488700841101954403335851499366387495933240042061296323668983575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS000G005082P01AtanPositive.lo) = N3.frac (1721880125801) 1099511627776 := root129_rdn_cert (1721880125801 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1721880125803 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (113939739383746441608252708348554968060639726660762606974316367497634106164091528160384874516989895116079840640206325294289494253638094922893035161564014082441 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4997997783397577935941863052274605270124093613675186034455501912989408071517770706434153743408531909655284689207211888844267252000791013252273809290969481215 rfl
  have hInt17 : (113939739383746441608252708348554968060639726660762606974316367497634106164091528160384874516989895116079840640206325294289494253638094922893035161564014082441 : Int) * 1099511627776 ≤ (1721880125803 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 67758558518592671808045450117314648618675406591125351799721667024992584668633361418517570433039201002977043723580032522302546371023536052347726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS000G005082P01AtanPositive.hi) = N3.frac (1721880125803) 1099511627776 := root129_rup_cert (1721880125803 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G005082P01AtanValue.lo = N3.frac (1721880125801) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G005082P01AtanValue.hi = N3.frac (1721880125803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1721880125801 : Int) * 1099511627776 = (1721880125801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G005082P01AtanPositive.lo) = q11EdgeS000G005082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1721880125803 : Int) * 1099511627776 = (1721880125803 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G005082P01AtanPositive.hi) = q11EdgeS000G005082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G005082P01 : EV := ⟨⟨((-38693409 : Rat) / 67108864), ((-633952813053 : Rat) / 1099511627776)⟩, ⟨((779239417483 : Rat) / 1099511627776), ((194809854371 : Rat) / 274877906944)⟩, ⟨((1721880125801 : Rat) / 1099511627776), ((1721880125803 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G005082P01AtU_exact : edge q11EdgeS000G005082P01U q11EdgeS000G005082Y = q11EdgeS000G005082P01 := by
  refine q11Edge082_exact q11EdgeS000G005082P01U q11EdgeS000G005082Y q11EdgeS000G005082P01LogArgument q11EdgeS000G005082P01AtanArgument q11EdgeS000G005082P01LogValue q11EdgeS000G005082P01AtanValue q11EdgeS000G005082P01
    q11EdgeS000G005082P01LogArgument_exact q11EdgeS000G005082P01AtanArgument_exact q11EdgeS000G005082P01LogValue_exact q11EdgeS000G005082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G005082P01U = N3.frac (79351197414071915447) (39063195136953702500) := rfl
  have hBridge5 : q11EdgeS000G005082Y = N3.frac (150942201250000) (15625278054781481) := rfl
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
  have hInt17 : 0 < (39063195136953702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39063195136953702499 rfl
  have hInt18 : (0 : Int) * 39063195136953702500 ≤ (79351197414071915447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79351197414071915447 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G005082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15625278054781481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15625278054781480 rfl
  have hInt22 : (0 : Int) * 15625278054781481 ≤ (150942201250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150942201250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G005082P01LogValue.lo = N3.frac (779239417483) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G005082P01LogValue.hi = N3.frac (194809854371) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (779239417483 : Int) * (1099511627776 : Int) = (779239417483 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.lo) = N3.frac (779239417483) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (194809854371 : Int) * (274877906944 : Int) = (194809854371 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.hi) = N3.frac (194809854371) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G005082P01AtanValue.lo = N3.frac (1721880125801) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G005082P01AtanValue.hi = N3.frac (1721880125803) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((779239417483 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320272210293 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.lo) - (1 : Rat)) = N3.frac (-320272210293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (42950437271163492685725040640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79351197414071915447 : Int) * (-320272210293 : Int) * (42950437271163492685725040640000 : Int) = (-25413983385200998301466899095971 : Int) * 39063195136953702500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.lo) - (1 : Rat))) = N3.frac (-25413983385200998301466899095971) (42950437271163492685725040640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150942201250000 : Int) * (1721880125801 : Int) * (1073760931779087317143126016 : Int) = (16244023529814366215703125 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G005082Y * q11EdgeS000G005082P01AtanValue.lo) = N3.frac (16244023529814366215703125) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42950437271163492685725040640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42950437271163492685725040640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25413983385200998301466899095971 : Int) * 1073760931779087317143126016 + (16244023529814366215703125 : Int) * 42950437271163492685725040640000) * (42950437271163492685725040640000 : Int) = (-24764222444008423652838774095971 : Int) * 42950437271163492685725040640000 * 1073760931779087317143126016 := rfl
  have hBridge57 : ((q11EdgeS000G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P01AtanValue.lo)) = N3.frac (-24764222444008423652838774095971) (42950437271163492685725040640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((194809854371 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80068052573 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.hi) - (1 : Rat)) = N3.frac (-80068052573) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39063195136953702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10737609317790873171431260160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79351197414071915447 : Int) * (-80068052573 : Int) * (10737609317790873171431260160000 : Int) = (-6353495846280411776013206795131 : Int) * 39063195136953702500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.hi) - (1 : Rat))) = N3.frac (-6353495846280411776013206795131) (10737609317790873171431260160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15625278054781481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (150942201250000 : Int) * (1721880125803 : Int) * (1073760931779087317143126016 : Int) = (16244023529833233990859375 : Int) * 15625278054781481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G005082Y * q11EdgeS000G005082P01AtanValue.hi) = N3.frac (16244023529833233990859375) (1073760931779087317143126016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10737609317790873171431260160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073760931779087317143126016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10737609317790873171431260160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6353495846280411776013206795131 : Int) * 1073760931779087317143126016 + (16244023529833233990859375 : Int) * 10737609317790873171431260160000) * (10737609317790873171431260160000 : Int) = (-6191055610982079436104613045131 : Int) * 10737609317790873171431260160000 * 1073760931779087317143126016 := rfl
  have hBridge77 : ((q11EdgeS000G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P01AtanValue.hi)) = N3.frac (-6191055610982079436104613045131) (10737609317790873171431260160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42950437271163492685725040640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-633952813056 : Int) * 42950437271163492685725040640000 ≤ (-24764222444008423652838774095971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20709549416889619118505542549504 rfl
  have hInt80 : (-24764222444008423652838774095971 : Int) * 1099511627776 < ((-633952813056 : Int)+1) * 42950437271163492685725040640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22240887854273873567219498090495 rfl
  have hBridge81 : (rdn ((q11EdgeS000G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P01AtanValue.lo))) = N3.frac (-633952813056) 1099511627776 := root129_rdn_cert (-633952813056 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10737609317790873171431260160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-633952813053 : Int)-1) * 10737609317790873171431260160000 < (-6191055610982079436104613045131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5721513159066491949528167481343 rfl
  have hInt84 : (-6191055610982079436104613045131 : Int) * 1099511627776 ≤ (-633952813053 : Int) * 10737609317790873171431260160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5016096158724381221903092678656 rfl
  have hBridge85 : (rup ((q11EdgeS000G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P01AtanValue.hi))) = N3.frac (-633952813053) 1099511627776 := root129_rup_cert (-633952813053 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G005082P01.g.lo = N3.frac (-38693409) (67108864) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (67108864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-633952813056 : Int) * 67108864 = (-38693409 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P01AtanValue.lo))) = q11EdgeS000G005082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G005082P01.g.hi = N3.frac (-633952813053) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-633952813053 : Int) * 1099511627776 = (-633952813053 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G005082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G005082Y * q11EdgeS000G005082P01AtanValue.hi))) = q11EdgeS000G005082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G005082P01.l.lo = N3.frac (779239417483) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (779239417483 : Int) * 1099511627776 = (779239417483 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.lo) = q11EdgeS000G005082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G005082P01.l.hi = N3.frac (194809854371) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (194809854371 : Int) * 274877906944 = (194809854371 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G005082P01LogValue.hi) = q11EdgeS000G005082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G005082P01.a.lo = N3.frac (1721880125801) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1721880125801 : Int) * 1099511627776 = (1721880125801 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G005082P01AtanValue.lo = q11EdgeS000G005082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G005082P01.a.hi = N3.frac (1721880125803) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1721880125803 : Int) * 1099511627776 = (1721880125803 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G005082P01AtanValue.hi = q11EdgeS000G005082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G005082P01_exact : edge (q11EdgeS000G005082X - pinnedEdge 1) q11EdgeS000G005082Y = q11EdgeS000G005082P01 := by
  rw [q11EdgeS000G005082P01U_exact]
  exact q11EdgeS000G005082P01AtU_exact

end Li2Lean.P0.Q11Data
end
