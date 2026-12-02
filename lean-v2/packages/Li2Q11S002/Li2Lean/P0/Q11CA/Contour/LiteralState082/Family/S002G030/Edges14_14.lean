/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G030.Coordinates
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
def q11EdgeS002G030082E0U : Rat := ((751661227978841587081 : Rat) / 314755472843930845000)
def q11EdgeS002G030082E0LogArgument : Rat := ((568690828253178111808650719373250906100561 : Rat) / 99071007685206487618886951142414025000000)
def q11EdgeS002G030082E0AtanArgument : Rat := ((751661227978841587081 : Rat) / 60796600287500000000)
theorem q11EdgeS002G030082E0U_exact : q11EdgeS002G030082X = q11EdgeS002G030082E0U := by
  have hBridge1 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : q11EdgeS002G030082E0U = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751661227978841587081 : Int) * 314755472843930845000 = (751661227978841587081 : Int) * 314755472843930845000 := rfl
  have hBridge6 : q11EdgeS002G030082X = q11EdgeS002G030082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G030082E0LogArgument_exact : q11EdgeS002G030082E0U ^ 2 + q11EdgeS002G030082Y ^ 2 = q11EdgeS002G030082E0LogArgument := by
  have hBridge1 : q11EdgeS002G030082E0U = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hInt2 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (751661227978841587081 : Int) * (751661227978841587081 : Int) * (99071007685206487618886951142414025000000 : Int) = (564994601646660066725994469373250906100561 : Int) * 314755472843930845000 * 314755472843930845000 := rfl
  have hBridge6 : (q11EdgeS002G030082E0U * q11EdgeS002G030082E0U) = N3.frac (564994601646660066725994469373250906100561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0U ^ 2) = (q11EdgeS002G030082E0U * q11EdgeS002G030082E0U) := pow_two q11EdgeS002G030082E0U
  have hBridge8 : (q11EdgeS002G030082E0U ^ 2) = N3.frac (564994601646660066725994469373250906100561) (99071007685206487618886951142414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt10 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12159320057500000 : Int) * (12159320057500000 : Int) * (3962840307408259504755478045696561 : Int) = (147849064260721803306250000000000 : Int) * 62951094568786169 * 62951094568786169 := rfl
  have hBridge14 : (q11EdgeS002G030082Y * q11EdgeS002G030082Y) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G030082Y ^ 2) = (q11EdgeS002G030082Y * q11EdgeS002G030082Y) := pow_two q11EdgeS002G030082Y
  have hBridge16 : (q11EdgeS002G030082Y ^ 2) = N3.frac (147849064260721803306250000000000) (3962840307408259504755478045696561) := hBridge15.trans hBridge14
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3962840307408259504755478045696561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((564994601646660066725994469373250906100561 : Int) * 3962840307408259504755478045696561 + (147849064260721803306250000000000 : Int) * 99071007685206487618886951142414025000000) * (99071007685206487618886951142414025000000 : Int) = (568690828253178111808650719373250906100561 : Int) * 99071007685206487618886951142414025000000 * 3962840307408259504755478045696561 := rfl
  have hBridge21 : ((q11EdgeS002G030082E0U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = N3.frac (568690828253178111808650719373250906100561) (99071007685206487618886951142414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G030082E0LogArgument = N3.frac (568690828253178111808650719373250906100561) (99071007685206487618886951142414025000000) := rfl
  have hInt23 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (568690828253178111808650719373250906100561 : Int) * 99071007685206487618886951142414025000000 = (568690828253178111808650719373250906100561 : Int) * 99071007685206487618886951142414025000000 := rfl
  have hBridge26 : ((q11EdgeS002G030082E0U ^ 2) + (q11EdgeS002G030082Y ^ 2)) = q11EdgeS002G030082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G030082E0AtanArgument_exact : q11EdgeS002G030082E0U / q11EdgeS002G030082Y = q11EdgeS002G030082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G030082E0U = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge2 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
  have hInt3 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (12159320057500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (751661227978841587081 : Int) * 62951094568786169 * (60796600287500000000 : Int) = (751661227978841587081 : Int) * 314755472843930845000 * (12159320057500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G030082E0U / q11EdgeS002G030082Y) = N3.frac (751661227978841587081) (60796600287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G030082E0AtanArgument = N3.frac (751661227978841587081) (60796600287500000000) := rfl
  have hInt10 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (751661227978841587081 : Int) * 60796600287500000000 = (751661227978841587081 : Int) * 60796600287500000000 := rfl
  have hBridge13 : (q11EdgeS002G030082E0U / q11EdgeS002G030082Y) = q11EdgeS002G030082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G030082E0LogK : Int := 3
def q11EdgeS002G030082E0LogDown : Rat := ((788931838995 : Rat) / 1099511627776)
def q11EdgeS002G030082E0LogUp : Rat := ((197232959749 : Rat) / 274877906944)
def q11EdgeS002G030082E0LogY : Rat := ((-310579788781 : Rat) / 1888443466771)
theorem q11EdgeS002G030082E0LogK_exact : logRed q11EdgeS002G030082E0LogArgument = q11EdgeS002G030082E0LogK := by
  have hBridge1 : q11EdgeS002G030082E0LogArgument = N3.frac (568690828253178111808650719373250906100561) (99071007685206487618886951142414025000000) := rfl
  have hInt2 : (99071007685206487618886951142414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-15409475285142523475523663294049016042959 : Int) * 568690828253178111808650719373250906100561 + (88454003523405415268042729358293120433966 : Int) * 99071007685206487618886951142414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G030082E0LogArgument.num = (568690828253178111808650719373250906100561 : Int) ∧ q11EdgeS002G030082E0LogArgument.den = (99071007685206487618886951142414025000000 : Nat) := N3.canonical hInt2 (-15409475285142523475523663294049016042959) (88454003523405415268042729358293120433966) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 568690828253178111808650719373250906100561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (568690828253178111808650719373250906100561 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 568690828253178111808650719373250906100561 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 99071007685206487618886951142414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99071007685206487618886951142414025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99071007685206487618886951142414025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (396284030740825950475547804569656100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (568690828253178111808650719373250906100561 : Int) * 1 * (396284030740825950475547804569656100000000 : Int) = (568690828253178111808650719373250906100561 : Int) * 99071007685206487618886951142414025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G030082E0LogArgument / pow2z (2 : Int)) = N3.frac (568690828253178111808650719373250906100561) (396284030740825950475547804569656100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (396284030740825950475547804569656100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396284030740825950475547804569656099999999 rfl
  have hInt41 : (4 : Int) * 396284030740825950475547804569656100000000 < (568690828253178111808650719373250906100561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120936361796230533523760939841128318301682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G030082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G030082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G030082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 568690828253178111808650719373250906100561 : Int) - (Nat.log2 99071007685206487618886951142414025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G030082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G030082E0LogDown_exact : rdn (q11EdgeS002G030082E0LogArgument / pow2z q11EdgeS002G030082E0LogK) = q11EdgeS002G030082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G030082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G030082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E0LogArgument = N3.frac (568690828253178111808650719373250906100561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (792568061481651900951095609139312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (568690828253178111808650719373250906100561 : Int) * 1 * (792568061481651900951095609139312200000000 : Int) = (568690828253178111808650719373250906100561 : Int) * 99071007685206487618886951142414025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E0LogArgument / pow2z q11EdgeS002G030082E0LogK) = N3.frac (568690828253178111808650719373250906100561) (792568061481651900951095609139312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (792568061481651900951095609139312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (788931838995 : Int) * 792568061481651900951095609139312200000000 ≤ (568690828253178111808650719373250906100561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 511657692198231417969179184055514856782336 rfl
  have hInt18 : (568690828253178111808650719373250906100561 : Int) * 1099511627776 < ((788931838995 : Int)+1) * 792568061481651900951095609139312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280910369283420482981916425083797343217663 rfl
  have hBridge19 : (rdn (q11EdgeS002G030082E0LogArgument / pow2z q11EdgeS002G030082E0LogK)) = N3.frac (788931838995) 1099511627776 := root129_rdn_cert (788931838995 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082E0LogDown = N3.frac (788931838995) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788931838995 : Int) * 1099511627776 = (788931838995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G030082E0LogArgument / pow2z q11EdgeS002G030082E0LogK)) = q11EdgeS002G030082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082E0LogUp_exact : rup (q11EdgeS002G030082E0LogArgument / pow2z q11EdgeS002G030082E0LogK) = q11EdgeS002G030082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G030082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G030082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G030082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E0LogArgument = N3.frac (568690828253178111808650719373250906100561) (99071007685206487618886951142414025000000) := rfl
  have hInt10 : (99071007685206487618886951142414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (792568061481651900951095609139312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (568690828253178111808650719373250906100561 : Int) * 1 * (792568061481651900951095609139312200000000 : Int) = (568690828253178111808650719373250906100561 : Int) * 99071007685206487618886951142414025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E0LogArgument / pow2z q11EdgeS002G030082E0LogK) = N3.frac (568690828253178111808650719373250906100561) (792568061481651900951095609139312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (792568061481651900951095609139312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((788931838996 : Int)-1) * 792568061481651900951095609139312200000000 < (568690828253178111808650719373250906100561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511657692198231417969179184055514856782335 rfl
  have hInt18 : (568690828253178111808650719373250906100561 : Int) * 1099511627776 ≤ (788931838996 : Int) * 792568061481651900951095609139312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280910369283420482981916425083797343217664 rfl
  have hBridge19 : (rup (q11EdgeS002G030082E0LogArgument / pow2z q11EdgeS002G030082E0LogK)) = N3.frac (788931838996) 1099511627776 := root129_rup_cert (788931838996 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G030082E0LogUp = N3.frac (197232959749) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (788931838996 : Int) * 274877906944 = (197232959749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G030082E0LogArgument / pow2z q11EdgeS002G030082E0LogK)) = q11EdgeS002G030082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G030082E0LogY_exact : logCoordinate q11EdgeS002G030082E0LogDown = q11EdgeS002G030082E0LogY := by
  have hBridge1 : q11EdgeS002G030082E0LogDown = N3.frac (788931838995) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((788931838995 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-310579788781 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G030082E0LogDown - (1 : Rat)) = N3.frac (-310579788781) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((788931838995 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1888443466771 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G030082E0LogDown + (1 : Rat)) = N3.frac (1888443466771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-310579788781 : Int) * 1099511627776 * (1888443466771 : Int) = (-310579788781 : Int) * 1099511627776 * (1888443466771 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G030082E0LogDown - (1 : Rat)) / (q11EdgeS002G030082E0LogDown + (1 : Rat))) = N3.frac (-310579788781) (1888443466771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G030082E0LogDown = ((q11EdgeS002G030082E0LogDown - (1 : Rat)) / (q11EdgeS002G030082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G030082E0LogDown = N3.frac (-310579788781) (1888443466771) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt23 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-310579788781 : Int) * 1888443466771 = (-310579788781 : Int) * 1888443466771 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G030082E0LogDown = q11EdgeS002G030082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G030082E0LogH0 : Rat := ((2016997774506100715303821302240221663138404807276565533187933869939999590138800016815282817495555315551176859662993717752538828 : Rat) / 1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465)
def q11EdgeS002G030082E0LogH1 : Rat := ((189907578400602077818243925562788608954355752799119441986737283008895861022919079463774539321639311683 : Rat) / 560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865)
def q11EdgeS002G030082E0LogH2 : Rat := ((32051232824563356312024745872218507599401445171341715071010373059790918167648 : Rat) / 157154625403316088878376321700806018144188702034332566477747360755210273779265)
def q11EdgeS002G030082E0LogH3 : Rat := ((1286147618935804987736154782003004806939281486353119 : Rat) / 8813515795041700635978454077174343578916638612291333)
def q11EdgeS002G030082E0LogH4 : Rat := ((40096544245884057954024500 : Rat) / 353055653991817225135477659)
def q11EdgeS002G030082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082E0LogP1 : Rat := ((96459805199250573465961 : Rat) / 3566218727190072981166441)
def q11EdgeS002G030082E0LogP2 : Rat := ((9304494019077367965030335421724321708425653521 : Rat) / 12717916010161184178901088134450712235088944606481)
def q11EdgeS002G030082E0LogP3 : Rat := ((897509680557794962931842809851568585266273267515460464538443473298681 : Rat) / 45354870246267269517568924011776628613041472448580827266305154619108304121)
def q11EdgeS002G030082E0LogP4 : Rat := ((86573608951046511896779899972008523210450085545605206580883414360815992116875048655939697441 : Rat) / 161745387641514173798835686322631509366407087661838292758164021273061529262672405133092059947203361)
def q11EdgeS002G030082E0LogP5 : Rat := ((8350873454814042314007441124742743261458830395385439450302118230918649061699336218548472223787938120336201052305801 : Rat) / 576819430443785637256284777791804306452532369942205890341741101123637381175080630979848341660818224639894067988161615608201)
def q11EdgeS002G030082E0LogP6 : Rat := ((805523626694955157684275424832500231211360141830766554258432951835054691681463395197212744458421595035092054780194811633915399007436339761 : Rat) / 2057064255055740049096170564826947058740652010858102616950601356091280901518971749150411703456566555381978205246393731038557060538571499580625582641)
theorem q11EdgeS002G030082E0LogH6_exact : hsum (q11EdgeS002G030082E0LogY ^ 2) 6 0 = q11EdgeS002G030082E0LogH6 := by
  have hBridge1 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt2 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge6 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge8 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G030082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G030082E0LogH5_exact : hsum (q11EdgeS002G030082E0LogY ^ 2) 5 1 = q11EdgeS002G030082E0LogH5 := by
  have hBridge1 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt2 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge6 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge8 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96459805199250573465961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3566218727190072981166441 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH6)) = q11EdgeS002G030082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082E0LogY ^ 2) 5 0 q11EdgeS002G030082E0LogH6 q11EdgeS002G030082E0LogH5 q11EdgeS002G030082E0LogH6_exact hBridge32
theorem q11EdgeS002G030082E0LogH4_exact : hsum (q11EdgeS002G030082E0LogY ^ 2) 4 2 = q11EdgeS002G030082E0LogH4 := by
  have hBridge1 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt2 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge6 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge8 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E0LogH4 = N3.frac (40096544245884057954024500) (353055653991817225135477659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39228405999090802792830851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96459805199250573465961 : Int) * (1 : Int) * (39228405999090802792830851 : Int) = (96459805199250573465961 : Int) * 3566218727190072981166441 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH5) = N3.frac (96459805199250573465961) (39228405999090802792830851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39228405999090802792830851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353055653991817225135477659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39228405999090802792830851 + (96459805199250573465961 : Int) * 9) * (353055653991817225135477659 : Int) = (40096544245884057954024500 : Int) * 9 * 39228405999090802792830851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH5)) = N3.frac (40096544245884057954024500) (353055653991817225135477659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353055653991817225135477659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353055653991817225135477659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40096544245884057954024500 : Int) * 353055653991817225135477659 = (40096544245884057954024500 : Int) * 353055653991817225135477659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH5)) = q11EdgeS002G030082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082E0LogY ^ 2) 4 1 q11EdgeS002G030082E0LogH5 q11EdgeS002G030082E0LogH4 q11EdgeS002G030082E0LogH5_exact hBridge32
theorem q11EdgeS002G030082E0LogH3_exact : hsum (q11EdgeS002G030082E0LogY ^ 2) 3 3 = q11EdgeS002G030082E0LogH3 := by
  have hBridge1 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt2 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge6 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge8 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E0LogH3 = N3.frac (1286147618935804987736154782003004806939281486353119) (8813515795041700635978454077174343578916638612291333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082E0LogH4 = N3.frac (40096544245884057954024500) (353055653991817225135477659) := rfl
  have hInt19 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353055653991817225135477659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1259073685005957233711207725310620511273805516041619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96459805199250573465961 : Int) * (40096544245884057954024500 : Int) * (1259073685005957233711207725310620511273805516041619 : Int) = (3867704847121107717849579527483470809353710044500 : Int) * 3566218727190072981166441 * 353055653991817225135477659 := rfl
  have hBridge23 : ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH4) = N3.frac (3867704847121107717849579527483470809353710044500) (1259073685005957233711207725310620511273805516041619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1259073685005957233711207725310620511273805516041619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8813515795041700635978454077174343578916638612291333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1259073685005957233711207725310620511273805516041619 + (3867704847121107717849579527483470809353710044500 : Int) * 7) * (8813515795041700635978454077174343578916638612291333 : Int) = (1286147618935804987736154782003004806939281486353119 : Int) * 7 * 1259073685005957233711207725310620511273805516041619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH4)) = N3.frac (1286147618935804987736154782003004806939281486353119) (8813515795041700635978454077174343578916638612291333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8813515795041700635978454077174343578916638612291333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8813515795041700635978454077174343578916638612291333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1286147618935804987736154782003004806939281486353119 : Int) * 8813515795041700635978454077174343578916638612291333 = (1286147618935804987736154782003004806939281486353119 : Int) * 8813515795041700635978454077174343578916638612291333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH4)) = q11EdgeS002G030082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082E0LogY ^ 2) 3 2 q11EdgeS002G030082E0LogH4 q11EdgeS002G030082E0LogH3 q11EdgeS002G030082E0LogH4_exact hBridge32
theorem q11EdgeS002G030082E0LogH2_exact : hsum (q11EdgeS002G030082E0LogY ^ 2) 2 4 = q11EdgeS002G030082E0LogH2 := by
  have hBridge1 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt2 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge6 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge8 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E0LogH2 = N3.frac (32051232824563356312024745872218507599401445171341715071010373059790918167648) (157154625403316088878376321700806018144188702034332566477747360755210273779265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082E0LogH3 = N3.frac (1286147618935804987736154782003004806939281486353119) (8813515795041700635978454077174343578916638612291333) := rfl
  have hInt19 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8813515795041700635978454077174343578916638612291333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31430925080663217775675264340161203628837740406866513295549472151042054755853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96459805199250573465961 : Int) * (1286147618935804987736154782003004806939281486353119 : Int) * (31430925080663217775675264340161203628837740406866513295549472151042054755853 : Int) = (124061548780027707269896306411460794112740952895040355092180181749772682359 : Int) * 3566218727190072981166441 * 8813515795041700635978454077174343578916638612291333 := rfl
  have hBridge23 : ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH3) = N3.frac (124061548780027707269896306411460794112740952895040355092180181749772682359) (31430925080663217775675264340161203628837740406866513295549472151042054755853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31430925080663217775675264340161203628837740406866513295549472151042054755853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (157154625403316088878376321700806018144188702034332566477747360755210273779265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31430925080663217775675264340161203628837740406866513295549472151042054755853 + (124061548780027707269896306411460794112740952895040355092180181749772682359 : Int) * 5) * (157154625403316088878376321700806018144188702034332566477747360755210273779265 : Int) = (32051232824563356312024745872218507599401445171341715071010373059790918167648 : Int) * 5 * 31430925080663217775675264340161203628837740406866513295549472151042054755853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH3)) = N3.frac (32051232824563356312024745872218507599401445171341715071010373059790918167648) (157154625403316088878376321700806018144188702034332566477747360755210273779265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (157154625403316088878376321700806018144188702034332566477747360755210273779265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (157154625403316088878376321700806018144188702034332566477747360755210273779265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32051232824563356312024745872218507599401445171341715071010373059790918167648 : Int) * 157154625403316088878376321700806018144188702034332566477747360755210273779265 = (32051232824563356312024745872218507599401445171341715071010373059790918167648 : Int) * 157154625403316088878376321700806018144188702034332566477747360755210273779265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH3)) = q11EdgeS002G030082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082E0LogY ^ 2) 2 3 q11EdgeS002G030082E0LogH3 q11EdgeS002G030082E0LogH2 q11EdgeS002G030082E0LogH3_exact hBridge32
theorem q11EdgeS002G030082E0LogH1_exact : hsum (q11EdgeS002G030082E0LogY ^ 2) 1 5 = q11EdgeS002G030082E0LogH1 := by
  have hBridge1 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt2 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge6 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge8 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E0LogH1 = N3.frac (189907578400602077818243925562788608954355752799119441986737283008895861022919079463774539321639311683) (560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082E0LogH2 = N3.frac (32051232824563356312024745872218507599401445171341715071010373059790918167648) (157154625403316088878376321700806018144188702034332566477747360755210273779265) := rfl
  have hInt19 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (157154625403316088878376321700806018144188702034332566477747360755210273779265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96459805199250573465961 : Int) * (32051232824563356312024745872218507599401445171341715071010373059790918167648 : Int) * (560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865 : Int) = (3091655674653207080588707860149215636155566549696213851057838438509794724532451535053210082619429728 : Int) * 3566218727190072981166441 * 157154625403316088878376321700806018144188702034332566477747360755210273779265 := rfl
  have hBridge23 : ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH2) = N3.frac (3091655674653207080588707860149215636155566549696213851057838438509794724532451535053210082619429728) (560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865 + (3091655674653207080588707860149215636155566549696213851057838438509794724532451535053210082619429728 : Int) * 3) * (560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865 : Int) = (189907578400602077818243925562788608954355752799119441986737283008895861022919079463774539321639311683 : Int) * 3 * 560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH2)) = N3.frac (189907578400602077818243925562788608954355752799119441986737283008895861022919079463774539321639311683) (560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (189907578400602077818243925562788608954355752799119441986737283008895861022919079463774539321639311683 : Int) * 560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865 = (189907578400602077818243925562788608954355752799119441986737283008895861022919079463774539321639311683 : Int) * 560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH2)) = q11EdgeS002G030082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082E0LogY ^ 2) 1 4 q11EdgeS002G030082E0LogH2 q11EdgeS002G030082E0LogH1 q11EdgeS002G030082E0LogH2_exact hBridge32
theorem q11EdgeS002G030082E0LogH0_exact : hsum (q11EdgeS002G030082E0LogY ^ 2) 0 6 = q11EdgeS002G030082E0LogH0 := by
  have hBridge1 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt2 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge6 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge8 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G030082E0LogH0 = N3.frac (2016997774506100715303821302240221663138404807276565533187933869939999590138800016815282817495555315551176859662993717752538828) (1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G030082E0LogH1 = N3.frac (189907578400602077818243925562788608954355752799119441986737283008895861022919079463774539321639311683) (560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865) := rfl
  have hInt19 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (96459805199250573465961 : Int) * (189907578400602077818243925562788608954355752799119441986737283008895861022919079463774539321639311683 : Int) * (1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465 : Int) = (18318448018383482210794547191619741280380145426822123153800954546596064367145630470108313640820167173943914084013719670122363 : Int) * 3566218727190072981166441 * 560447768177846612212965653107918179954600558748269684407038333711158198895159883786163987717059645865 := rfl
  have hBridge23 : ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH1) = N3.frac (18318448018383482210794547191619741280380145426822123153800954546596064367145630470108313640820167173943914084013719670122363) (1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465 + (18318448018383482210794547191619741280380145426822123153800954546596064367145630470108313640820167173943914084013719670122363 : Int) * 1) * (1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465 : Int) = (2016997774506100715303821302240221663138404807276565533187933869939999590138800016815282817495555315551176859662993717752538828 : Int) * 1 * 1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH1)) = N3.frac (2016997774506100715303821302240221663138404807276565533187933869939999590138800016815282817495555315551176859662993717752538828) (1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2016997774506100715303821302240221663138404807276565533187933869939999590138800016815282817495555315551176859662993717752538828 : Int) * 1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465 = (2016997774506100715303821302240221663138404807276565533187933869939999590138800016815282817495555315551176859662993717752538828 : Int) * 1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G030082E0LogY ^ 2) * q11EdgeS002G030082E0LogH1)) = q11EdgeS002G030082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G030082E0LogY ^ 2) 0 5 q11EdgeS002G030082E0LogH1 q11EdgeS002G030082E0LogH0 q11EdgeS002G030082E0LogH1_exact hBridge32
theorem q11EdgeS002G030082E0LogP0_exact : (q11EdgeS002G030082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G030082E0LogP0 := by
  have hBridge1 : q11EdgeS002G030082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G030082E0LogP1_exact : (q11EdgeS002G030082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G030082E0LogP1 := by
  have hBridge1 : q11EdgeS002G030082E0LogP1 = N3.frac (96459805199250573465961) (3566218727190072981166441) := rfl
  have hBridge2 : q11EdgeS002G030082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt4 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge8 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge10 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (96459805199250573465961 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1 * 3566218727190072981166441 := rfl
  have hBridge15 : (q11EdgeS002G030082E0LogP0 * (q11EdgeS002G030082E0LogY ^ 2)) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (96459805199250573465961 : Int) * 3566218727190072981166441 = (96459805199250573465961 : Int) * 3566218727190072981166441 := rfl
  have hBridge19 : (q11EdgeS002G030082E0LogP0 * (q11EdgeS002G030082E0LogY ^ 2)) = q11EdgeS002G030082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E0LogY ^ 2) 0 q11EdgeS002G030082E0LogP0 q11EdgeS002G030082E0LogP1 q11EdgeS002G030082E0LogP0_exact hBridge19
theorem q11EdgeS002G030082E0LogP2_exact : (q11EdgeS002G030082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G030082E0LogP2 := by
  have hBridge1 : q11EdgeS002G030082E0LogP2 = N3.frac (9304494019077367965030335421724321708425653521) (12717916010161184178901088134450712235088944606481) := rfl
  have hBridge2 : q11EdgeS002G030082E0LogP1 = N3.frac (96459805199250573465961) (3566218727190072981166441) := rfl
  have hBridge3 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt4 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge8 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge10 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge9.trans hBridge8
  have hInt11 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12717916010161184178901088134450712235088944606481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96459805199250573465961 : Int) * (96459805199250573465961 : Int) * (12717916010161184178901088134450712235088944606481 : Int) = (9304494019077367965030335421724321708425653521 : Int) * 3566218727190072981166441 * 3566218727190072981166441 := rfl
  have hBridge15 : (q11EdgeS002G030082E0LogP1 * (q11EdgeS002G030082E0LogY ^ 2)) = N3.frac (9304494019077367965030335421724321708425653521) (12717916010161184178901088134450712235088944606481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12717916010161184178901088134450712235088944606481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12717916010161184178901088134450712235088944606481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9304494019077367965030335421724321708425653521 : Int) * 12717916010161184178901088134450712235088944606481 = (9304494019077367965030335421724321708425653521 : Int) * 12717916010161184178901088134450712235088944606481 := rfl
  have hBridge19 : (q11EdgeS002G030082E0LogP1 * (q11EdgeS002G030082E0LogY ^ 2)) = q11EdgeS002G030082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E0LogY ^ 2) 1 q11EdgeS002G030082E0LogP1 q11EdgeS002G030082E0LogP2 q11EdgeS002G030082E0LogP1_exact hBridge19
theorem q11EdgeS002G030082E0LogP3_exact : (q11EdgeS002G030082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G030082E0LogP3 := by
  have hBridge1 : q11EdgeS002G030082E0LogP3 = N3.frac (897509680557794962931842809851568585266273267515460464538443473298681) (45354870246267269517568924011776628613041472448580827266305154619108304121) := rfl
  have hBridge2 : q11EdgeS002G030082E0LogP2 = N3.frac (9304494019077367965030335421724321708425653521) (12717916010161184178901088134450712235088944606481) := rfl
  have hBridge3 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt4 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge8 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge10 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge9.trans hBridge8
  have hInt11 : (12717916010161184178901088134450712235088944606481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45354870246267269517568924011776628613041472448580827266305154619108304121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9304494019077367965030335421724321708425653521 : Int) * (96459805199250573465961 : Int) * (45354870246267269517568924011776628613041472448580827266305154619108304121 : Int) = (897509680557794962931842809851568585266273267515460464538443473298681 : Int) * 12717916010161184178901088134450712235088944606481 * 3566218727190072981166441 := rfl
  have hBridge15 : (q11EdgeS002G030082E0LogP2 * (q11EdgeS002G030082E0LogY ^ 2)) = N3.frac (897509680557794962931842809851568585266273267515460464538443473298681) (45354870246267269517568924011776628613041472448580827266305154619108304121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45354870246267269517568924011776628613041472448580827266305154619108304121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45354870246267269517568924011776628613041472448580827266305154619108304121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (897509680557794962931842809851568585266273267515460464538443473298681 : Int) * 45354870246267269517568924011776628613041472448580827266305154619108304121 = (897509680557794962931842809851568585266273267515460464538443473298681 : Int) * 45354870246267269517568924011776628613041472448580827266305154619108304121 := rfl
  have hBridge19 : (q11EdgeS002G030082E0LogP2 * (q11EdgeS002G030082E0LogY ^ 2)) = q11EdgeS002G030082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E0LogY ^ 2) 2 q11EdgeS002G030082E0LogP2 q11EdgeS002G030082E0LogP3 q11EdgeS002G030082E0LogP2_exact hBridge19
theorem q11EdgeS002G030082E0LogP4_exact : (q11EdgeS002G030082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G030082E0LogP4 := by
  have hBridge1 : q11EdgeS002G030082E0LogP4 = N3.frac (86573608951046511896779899972008523210450085545605206580883414360815992116875048655939697441) (161745387641514173798835686322631509366407087661838292758164021273061529262672405133092059947203361) := rfl
  have hBridge2 : q11EdgeS002G030082E0LogP3 = N3.frac (897509680557794962931842809851568585266273267515460464538443473298681) (45354870246267269517568924011776628613041472448580827266305154619108304121) := rfl
  have hBridge3 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt4 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge8 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge10 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge9.trans hBridge8
  have hInt11 : (45354870246267269517568924011776628613041472448580827266305154619108304121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (161745387641514173798835686322631509366407087661838292758164021273061529262672405133092059947203361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (897509680557794962931842809851568585266273267515460464538443473298681 : Int) * (96459805199250573465961 : Int) * (161745387641514173798835686322631509366407087661838292758164021273061529262672405133092059947203361 : Int) = (86573608951046511896779899972008523210450085545605206580883414360815992116875048655939697441 : Int) * 45354870246267269517568924011776628613041472448580827266305154619108304121 * 3566218727190072981166441 := rfl
  have hBridge15 : (q11EdgeS002G030082E0LogP3 * (q11EdgeS002G030082E0LogY ^ 2)) = N3.frac (86573608951046511896779899972008523210450085545605206580883414360815992116875048655939697441) (161745387641514173798835686322631509366407087661838292758164021273061529262672405133092059947203361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (161745387641514173798835686322631509366407087661838292758164021273061529262672405133092059947203361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (161745387641514173798835686322631509366407087661838292758164021273061529262672405133092059947203361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86573608951046511896779899972008523210450085545605206580883414360815992116875048655939697441 : Int) * 161745387641514173798835686322631509366407087661838292758164021273061529262672405133092059947203361 = (86573608951046511896779899972008523210450085545605206580883414360815992116875048655939697441 : Int) * 161745387641514173798835686322631509366407087661838292758164021273061529262672405133092059947203361 := rfl
  have hBridge19 : (q11EdgeS002G030082E0LogP3 * (q11EdgeS002G030082E0LogY ^ 2)) = q11EdgeS002G030082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E0LogY ^ 2) 3 q11EdgeS002G030082E0LogP3 q11EdgeS002G030082E0LogP4 q11EdgeS002G030082E0LogP3_exact hBridge19
theorem q11EdgeS002G030082E0LogP5_exact : (q11EdgeS002G030082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G030082E0LogP5 := by
  have hBridge1 : q11EdgeS002G030082E0LogP5 = N3.frac (8350873454814042314007441124742743261458830395385439450302118230918649061699336218548472223787938120336201052305801) (576819430443785637256284777791804306452532369942205890341741101123637381175080630979848341660818224639894067988161615608201) := rfl
  have hBridge2 : q11EdgeS002G030082E0LogP4 = N3.frac (86573608951046511896779899972008523210450085545605206580883414360815992116875048655939697441) (161745387641514173798835686322631509366407087661838292758164021273061529262672405133092059947203361) := rfl
  have hBridge3 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt4 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge8 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge10 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge9.trans hBridge8
  have hInt11 : (161745387641514173798835686322631509366407087661838292758164021273061529262672405133092059947203361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (576819430443785637256284777791804306452532369942205890341741101123637381175080630979848341660818224639894067988161615608201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86573608951046511896779899972008523210450085545605206580883414360815992116875048655939697441 : Int) * (96459805199250573465961 : Int) * (576819430443785637256284777791804306452532369942205890341741101123637381175080630979848341660818224639894067988161615608201 : Int) = (8350873454814042314007441124742743261458830395385439450302118230918649061699336218548472223787938120336201052305801 : Int) * 161745387641514173798835686322631509366407087661838292758164021273061529262672405133092059947203361 * 3566218727190072981166441 := rfl
  have hBridge15 : (q11EdgeS002G030082E0LogP4 * (q11EdgeS002G030082E0LogY ^ 2)) = N3.frac (8350873454814042314007441124742743261458830395385439450302118230918649061699336218548472223787938120336201052305801) (576819430443785637256284777791804306452532369942205890341741101123637381175080630979848341660818224639894067988161615608201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (576819430443785637256284777791804306452532369942205890341741101123637381175080630979848341660818224639894067988161615608201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (576819430443785637256284777791804306452532369942205890341741101123637381175080630979848341660818224639894067988161615608201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8350873454814042314007441124742743261458830395385439450302118230918649061699336218548472223787938120336201052305801 : Int) * 576819430443785637256284777791804306452532369942205890341741101123637381175080630979848341660818224639894067988161615608201 = (8350873454814042314007441124742743261458830395385439450302118230918649061699336218548472223787938120336201052305801 : Int) * 576819430443785637256284777791804306452532369942205890341741101123637381175080630979848341660818224639894067988161615608201 := rfl
  have hBridge19 : (q11EdgeS002G030082E0LogP4 * (q11EdgeS002G030082E0LogY ^ 2)) = q11EdgeS002G030082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E0LogY ^ 2) 4 q11EdgeS002G030082E0LogP4 q11EdgeS002G030082E0LogP5 q11EdgeS002G030082E0LogP4_exact hBridge19
theorem q11EdgeS002G030082E0LogP6_exact : (q11EdgeS002G030082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G030082E0LogP6 := by
  have hBridge1 : q11EdgeS002G030082E0LogP6 = N3.frac (805523626694955157684275424832500231211360141830766554258432951835054691681463395197212744458421595035092054780194811633915399007436339761) (2057064255055740049096170564826947058740652010858102616950601356091280901518971749150411703456566555381978205246393731038557060538571499580625582641) := rfl
  have hBridge2 : q11EdgeS002G030082E0LogP5 = N3.frac (8350873454814042314007441124742743261458830395385439450302118230918649061699336218548472223787938120336201052305801) (576819430443785637256284777791804306452532369942205890341741101123637381175080630979848341660818224639894067988161615608201) := rfl
  have hBridge3 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hInt4 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge8 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge10 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge9.trans hBridge8
  have hInt11 : (576819430443785637256284777791804306452532369942205890341741101123637381175080630979848341660818224639894067988161615608201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2057064255055740049096170564826947058740652010858102616950601356091280901518971749150411703456566555381978205246393731038557060538571499580625582641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8350873454814042314007441124742743261458830395385439450302118230918649061699336218548472223787938120336201052305801 : Int) * (96459805199250573465961 : Int) * (2057064255055740049096170564826947058740652010858102616950601356091280901518971749150411703456566555381978205246393731038557060538571499580625582641 : Int) = (805523626694955157684275424832500231211360141830766554258432951835054691681463395197212744458421595035092054780194811633915399007436339761 : Int) * 576819430443785637256284777791804306452532369942205890341741101123637381175080630979848341660818224639894067988161615608201 * 3566218727190072981166441 := rfl
  have hBridge15 : (q11EdgeS002G030082E0LogP5 * (q11EdgeS002G030082E0LogY ^ 2)) = N3.frac (805523626694955157684275424832500231211360141830766554258432951835054691681463395197212744458421595035092054780194811633915399007436339761) (2057064255055740049096170564826947058740652010858102616950601356091280901518971749150411703456566555381978205246393731038557060538571499580625582641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2057064255055740049096170564826947058740652010858102616950601356091280901518971749150411703456566555381978205246393731038557060538571499580625582641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2057064255055740049096170564826947058740652010858102616950601356091280901518971749150411703456566555381978205246393731038557060538571499580625582641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (805523626694955157684275424832500231211360141830766554258432951835054691681463395197212744458421595035092054780194811633915399007436339761 : Int) * 2057064255055740049096170564826947058740652010858102616950601356091280901518971749150411703456566555381978205246393731038557060538571499580625582641 = (805523626694955157684275424832500231211360141830766554258432951835054691681463395197212744458421595035092054780194811633915399007436339761 : Int) * 2057064255055740049096170564826947058740652010858102616950601356091280901518971749150411703456566555381978205246393731038557060538571499580625582641 := rfl
  have hBridge19 : (q11EdgeS002G030082E0LogP5 * (q11EdgeS002G030082E0LogY ^ 2)) = q11EdgeS002G030082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E0LogY ^ 2) 5 q11EdgeS002G030082E0LogP5 q11EdgeS002G030082E0LogP6 q11EdgeS002G030082E0LogP5_exact hBridge19
def q11EdgeS002G030082E0LogPositive : QI := ⟨((960698331011 : Rat) / 549755813888), ((480349165579 : Rat) / 274877906944)⟩
theorem q11EdgeS002G030082E0LogPositive_exact : logPos q11EdgeS002G030082E0LogArgument q11EdgeS002G030082E0LogK = q11EdgeS002G030082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G030082E0LogArgument q11EdgeS002G030082E0LogK q11EdgeS002G030082E0LogDown q11EdgeS002G030082E0LogUp q11EdgeS002G030082E0LogY q11EdgeS002G030082E0LogH0 q11EdgeS002G030082E0LogP6 q11EdgeS002G030082E0LogPositive
    q11EdgeS002G030082E0LogDown_exact q11EdgeS002G030082E0LogUp_exact q11EdgeS002G030082E0LogY_exact q11EdgeS002G030082E0LogH0_exact q11EdgeS002G030082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082E0LogDown = N3.frac (788931838995) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G030082E0LogUp = N3.frac (197232959749) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G030082E0LogY = N3.frac (-310579788781) (1888443466771) := rfl
  have hBridge7 : q11EdgeS002G030082E0LogH0 = N3.frac (2016997774506100715303821302240221663138404807276565533187933869939999590138800016815282817495555315551176859662993717752538828) (1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465) := rfl
  have hBridge8 : q11EdgeS002G030082E0LogP6 = N3.frac (805523626694955157684275424832500231211360141830766554258432951835054691681463395197212744458421595035092054780194811633915399007436339761) (2057064255055740049096170564826947058740652010858102616950601356091280901518971749150411703456566555381978205246393731038557060538571499580625582641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (788931838995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 788931838994 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G030082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1888443466771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1888443466770 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-310579788781 : Int) * 1 < (0 : Int) * 1888443466771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310579788780 rfl
  have hBridge16 : q11EdgeS002G030082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G030082E0LogY) = N3.frac (310579788781) (1888443466771) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-310579788781) (1888443466771))
  have hInt18 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-310579788781 : Int) * (2016997774506100715303821302240221663138404807276565533187933869939999590138800016815282817495555315551176859662993717752538828 : Int) * (3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515 : Int) = (-626438742777851826754973834291936406260146298613230735148613146903760997848535079695289785750548141310186313670107467701713439226741288668 : Int) * 1888443466771 * 1998679326487717233093026755048601921858024661849743410034132915393403525771654386345174503854735148377232945578979998082416465 := rfl
  have hBridge22 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogH0) = N3.frac (-626438742777851826754973834291936406260146298613230735148613146903760997848535079695289785750548141310186313670107467701713439226741288668) (3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-626438742777851826754973834291936406260146298613230735148613146903760997848535079695289785750548141310186313670107467701713439226741288668 : Int) * (3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515 : Int) = (-1252877485555703653509947668583872812520292597226461470297226293807521995697070159390579571501096282620372627340214935403426878453482577336 : Int) * 1 * 3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogH0)) = N3.frac (-1252877485555703653509947668583872812520292597226461470297226293807521995697070159390579571501096282620372627340214935403426878453482577336) (3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2057064255055740049096170564826947058740652010858102616950601356091280901518971749150411703456566555381978205246393731038557060538571499580625582641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3884649553188166302158158086622125099288278660773787640509461093350232363590469249792813251197450149670236690051464357688094041672959283032092747907501797922211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (310579788781 : Int) * (805523626694955157684275424832500231211360141830766554258432951835054691681463395197212744458421595035092054780194811633915399007436339761 : Int) * (3884649553188166302158158086622125099288278660773787640509461093350232363590469249792813251197450149670236690051464357688094041672959283032092747907501797922211 : Int) = (250179357837024265991848810529506964113757896617521679068903282268981632494011979013333464013817907222648008656524185979293526119752915451275132021341 : Int) * 1888443466771 * 2057064255055740049096170564826947058740652010858102616950601356091280901518971749150411703456566555381978205246393731038557060538571499580625582641 := rfl
  have hBridge32 : ((-q11EdgeS002G030082E0LogY) * q11EdgeS002G030082E0LogP6) = N3.frac (250179357837024265991848810529506964113757896617521679068903282268981632494011979013333464013817907222648008656524185979293526119752915451275132021341) (3884649553188166302158158086622125099288278660773787640509461093350232363590469249792813251197450149670236690051464357688094041672959283032092747907501797922211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1888443466771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-310579788781 : Int) * (-310579788781 : Int) * (3566218727190072981166441 : Int) = (96459805199250573465961 : Int) * 1888443466771 * 1888443466771 := rfl
  have hBridge37 : (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) = N3.frac (96459805199250573465961) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G030082E0LogY ^ 2) = (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogY) := pow_two q11EdgeS002G030082E0LogY
  have hBridge39 : (q11EdgeS002G030082E0LogY ^ 2) = N3.frac (96459805199250573465961) (3566218727190072981166441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3566218727190072981166441 - (96459805199250573465961 : Int) * 1) * (3566218727190072981166441 : Int) = (3469758921990822407700480 : Int) * 1 * 3566218727190072981166441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G030082E0LogY ^ 2)) = N3.frac (3469758921990822407700480) (3566218727190072981166441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3884649553188166302158158086622125099288278660773787640509461093350232363590469249792813251197450149670236690051464357688094041672959283032092747907501797922211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3566218727190072981166441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3779576766622679007183608711588804716031880768213515287653118378168988239998215036210127868623968759445227369674141751505567508065809672374404400650932799406080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3469758921990822407700480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (250179357837024265991848810529506964113757896617521679068903282268981632494011979013333464013817907222648008656524185979293526119752915451275132021341 : Int) * 3566218727190072981166441 * (3779576766622679007183608711588804716031880768213515287653118378168988239998215036210127868623968759445227369674141751505567508065809672374404400650932799406080 : Int) = (250179357837024265991848810529506964113757896617521679068903282268981632494011979013333464013817907222648008656524185979293526119752915451275132021341 : Int) * 3884649553188166302158158086622125099288278660773787640509461093350232363590469249792813251197450149670236690051464357688094041672959283032092747907501797922211 * (3469758921990822407700480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G030082E0LogY) * q11EdgeS002G030082E0LogP6) / ((1 : Rat) - (q11EdgeS002G030082E0LogY ^ 2))) = N3.frac (250179357837024265991848810529506964113757896617521679068903282268981632494011979013333464013817907222648008656524185979293526119752915451275132021341) (3779576766622679007183608711588804716031880768213515287653118378168988239998215036210127868623968759445227369674141751505567508065809672374404400650932799406080) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3779576766622679007183608711588804716031880768213515287653118378168988239998215036210127868623968759445227369674141751505567508065809672374404400650932799406080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1889788383311339503591804355794402358015940384106757643826559189084494119999107518105063934311984379722613684837070875752783754032904836187202200325466399703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (250179357837024265991848810529506964113757896617521679068903282268981632494011979013333464013817907222648008656524185979293526119752915451275132021341 : Int) * (1889788383311339503591804355794402358015940384106757643826559189084494119999107518105063934311984379722613684837070875752783754032904836187202200325466399703040 : Int) = (250179357837024265991848810529506964113757896617521679068903282268981632494011979013333464013817907222648008656524185979293526119752915451275132021341 : Int) * 1 * 3779576766622679007183608711588804716031880768213515287653118378168988239998215036210127868623968759445227369674141751505567508065809672374404400650932799406080 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G030082E0LogY) * q11EdgeS002G030082E0LogP6) / ((1 : Rat) - (q11EdgeS002G030082E0LogY ^ 2)))) = N3.frac (250179357837024265991848810529506964113757896617521679068903282268981632494011979013333464013817907222648008656524185979293526119752915451275132021341) (1889788383311339503591804355794402358015940384106757643826559189084494119999107518105063934311984379722613684837070875752783754032904836187202200325466399703040) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G030082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G030082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G030082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G030082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((197232959749 : Int) * 1099511627776 - (788931838995 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G030082E0LogUp - q11EdgeS002G030082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (788931838995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (788931838995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (788931838995 : Int) = (1 : Int) * 1099511627776 * (788931838995 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G030082E0LogUp - q11EdgeS002G030082E0LogDown) / q11EdgeS002G030082E0LogDown) = N3.frac (1) (788931838995) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1889788383311339503591804355794402358015940384106757643826559189084494119999107518105063934311984379722613684837070875752783754032904836187202200325466399703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (436541116544919425329706806188506944701682228728661015723935172678518141719793836682269768826068391715923761197363372298893047181601017159243708275182738331402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1252877485555703653509947668583872812520292597226461470297226293807521995697070159390579571501096282620372627340214935403426878453482577336 : Int) * 1889788383311339503591804355794402358015940384106757643826559189084494119999107518105063934311984379722613684837070875752783754032904836187202200325466399703040 - (250179357837024265991848810529506964113757896617521679068903282268981632494011979013333464013817907222648008656524185979293526119752915451275132021341 : Int) * 3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515) * (436541116544919425329706806188506944701682228728661015723935172678518141719793836682269768826068391715923761197363372298893047181601017159243708275182738331402240 : Int) = (-144906094513402447693367923208901200919402942614598801420947377567992158005517824168672203728660616764246375908020925735708538083823489531623820772035043614407147 : Int) * 3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515 * 1889788383311339503591804355794402358015940384106757643826559189084494119999107518105063934311984379722613684837070875752783754032904836187202200325466399703040 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082E0LogY) * q11EdgeS002G030082E0LogP6) / ((1 : Rat) - (q11EdgeS002G030082E0LogY ^ 2))))) = N3.frac (-144906094513402447693367923208901200919402942614598801420947377567992158005517824168672203728660616764246375908020925735708538083823489531623820772035043614407147) (436541116544919425329706806188506944701682228728661015723935172678518141719793836682269768826068391715923761197363372298893047181601017159243708275182738331402240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G030082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (436541116544919425329706806188506944701682228728661015723935172678518141719793836682269768826068391715923761197363372298893047181601017159243708275182738331402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (41631805090419714482279472941256231756370756981721974918740765827037634059886344593264557726485099002449394340263688306702904432449437824177141978758119424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-144906094513402447693367923208901200919402942614598801420947377567992158005517824168672203728660616764246375908020925735708538083823489531623820772035043614407147 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 436541116544919425329706806188506944701682228728661015723935172678518141719793836682269768826068391715923761197363372298893047181601017159243708275182738331402240) * (41631805090419714482279472941256231756370756981721974918740765827037634059886344593264557726485099002449394340263688306702904432449437824177141978758119424000000000000000000000 : Int) = (72751582897319958974944620360082504746542082445551929114497887585041492374915601412527922080800281822239985653280837935067664715026501749766829035477221235125923413909217900549 : Int) * 436541116544919425329706806188506944701682228728661015723935172678518141719793836682269768826068391715923761197363372298893047181601017159243708275182738331402240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082E0LogY) * q11EdgeS002G030082E0LogP6) / ((1 : Rat) - (q11EdgeS002G030082E0LogY ^ 2))))) + ((q11EdgeS002G030082E0LogK : Rat) * L2.lo)) = N3.frac (72751582897319958974944620360082504746542082445551929114497887585041492374915601412527922080800281822239985653280837935067664715026501749766829035477221235125923413909217900549) (41631805090419714482279472941256231756370756981721974918740765827037634059886344593264557726485099002449394340263688306702904432449437824177141978758119424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1889788383311339503591804355794402358015940384106757643826559189084494119999107518105063934311984379722613684837070875752783754032904836187202200325466399703040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (87308223308983885065941361237701388940336445745732203144787034535703628343958767336453953765213678343184752239472674459778609436320203431848741655036547666280448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1252877485555703653509947668583872812520292597226461470297226293807521995697070159390579571501096282620372627340214935403426878453482577336 : Int) * 1889788383311339503591804355794402358015940384106757643826559189084494119999107518105063934311984379722613684837070875752783754032904836187202200325466399703040 + (250179357837024265991848810529506964113757896617521679068903282268981632494011979013333464013817907222648008656524185979293526119752915451275132021341 : Int) * 3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515) * (87308223308983885065941361237701388940336445745732203144787034535703628343958767336453953765213678343184752239472674459778609436320203431848741655036547666280448 : Int) = (-28981218879563916874532542464133410090954145038808530636730472367631768319449661991287733884900111277972500554231509147278872832277976092859594766709186524109521 : Int) * 3774392916275992098812155332449438439910301334089544430741669310186520185513157452273729944306395946585526858637404965364825481341610784515 * 1889788383311339503591804355794402358015940384106757643826559189084494119999107518105063934311984379722613684837070875752783754032904836187202200325466399703040 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082E0LogY) * q11EdgeS002G030082E0LogP6) / ((1 : Rat) - (q11EdgeS002G030082E0LogY ^ 2))))) = N3.frac (-28981218879563916874532542464133410090954145038808530636730472367631768319449661991287733884900111277972500554231509147278872832277976092859594766709186524109521) (87308223308983885065941361237701388940336445745732203144787034535703628343958767336453953765213678343184752239472674459778609436320203431848741655036547666280448) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (87308223308983885065941361237701388940336445745732203144787034535703628343958767336453953765213678343184752239472674459778609436320203431848741655036547666280448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (788931838995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (436541116544919425329706806188506944701682228728661015723935172678518141719793836682269768826068391715923761197363372298893047181601017159243708275182738331402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-28981218879563916874532542464133410090954145038808530636730472367631768319449661991287733884900111277972500554231509147278872832277976092859594766709186524109521 : Int) * 788931838995 + (1 : Int) * 87308223308983885065941361237701388940336445745732203144787034535703628343958767336453953765213678343184752239472674459778609436320203431848741655036547666280448) * (436541116544919425329706806188506944701682228728661015723935172678518141719793836682269768826068391715923761197363372298893047181601017159243708275182738331402240 : Int) = (-144906094397266252519430603019782481448685866461738268999215633918693901848155685440792448991938573210744188207088449604988633364212709242073430208212076083922453 : Int) * 87308223308983885065941361237701388940336445745732203144787034535703628343958767336453953765213678343184752239472674459778609436320203431848741655036547666280448 * 788931838995 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082E0LogY) * q11EdgeS002G030082E0LogP6) / ((1 : Rat) - (q11EdgeS002G030082E0LogY ^ 2))))) + ((q11EdgeS002G030082E0LogUp - q11EdgeS002G030082E0LogDown) / q11EdgeS002G030082E0LogDown)) = N3.frac (-144906094397266252519430603019782481448685866461738268999215633918693901848155685440792448991938573210744188207088449604988633364212709242073430208212076083922453) (436541116544919425329706806188506944701682228728661015723935172678518141719793836682269768826068391715923761197363372298893047181601017159243708275182738331402240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G030082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (436541116544919425329706806188506944701682228728661015723935172678518141719793836682269768826068391715923761197363372298893047181601017159243708275182738331402240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (41631805090419714482279472941256231756370756981721974918740765827037634059886344593264557726485099002449394340263688306702904432449437824177141978758119424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-144906094397266252519430603019782481448685866461738268999215633918693901848155685440792448991938573210744188207088449604988633364212709242073430208212076083922453 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 436541116544919425329706806188506944701682228728661015723935172678518141719793836682269768826068391715923761197363372298893047181601017159243708275182738331402240) * (41631805090419714482279472941256231756370756981721974918740765827037634059886344593264557726485099002449394340263688306702904432449437824177141978758119424000000000000000000000 : Int) = (72751582908395569629322266190118046066075067805833496998546043401642696217511077967962655391679171388999953171840358781040457912963787211807450764886226455726282865663363352571 : Int) * 436541116544919425329706806188506944701682228728661015723935172678518141719793836682269768826068391715923761197363372298893047181601017159243708275182738331402240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082E0LogY) * q11EdgeS002G030082E0LogP6) / ((1 : Rat) - (q11EdgeS002G030082E0LogY ^ 2))))) + ((q11EdgeS002G030082E0LogUp - q11EdgeS002G030082E0LogDown) / q11EdgeS002G030082E0LogDown)) + ((q11EdgeS002G030082E0LogK : Rat) * L2.hi)) = N3.frac (72751582908395569629322266190118046066075067805833496998546043401642696217511077967962655391679171388999953171840358781040457912963787211807450764886226455726282865663363352571) (41631805090419714482279472941256231756370756981721974918740765827037634059886344593264557726485099002449394340263688306702904432449437824177141978758119424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (41631805090419714482279472941256231756370756981721974918740765827037634059886344593264557726485099002449394340263688306702904432449437824177141978758119424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1921396662022 : Int) * 41631805090419714482279472941256231756370756981721974918740765827037634059886344593264557726485099002449394340263688306702904432449437824177141978758119424000000000000000000000 ≤ (72751582897319958974944620360082504746542082445551929114497887585041492374915601412527922080800281822239985653280837935067664715026501749766829035477221235125923413909217900549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29923063200828752509471859432924579259642196904426507936356630405786429508812006485012377102161816795471285062304678560969889200647294429636882998935965834435173323708274049024 rfl
  have hInt115 : (72751582897319958974944620360082504746542082445551929114497887585041492374915601412527922080800281822239985653280837935067664715026501749766829035477221235125923413909217900549 : Int) * 1099511627776 < ((1921396662022 : Int)+1) * 41631805090419714482279472941256231756370756981721974918740765827037634059886344593264557726485099002449394340263688306702904432449437824177141978758119424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11708741889590961972807613508331652496728560077295466982384135421251204551074338108252180624323282206978109277959009745733015231802143394540258979822153589564826676291725950975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082E0LogY) * q11EdgeS002G030082E0LogP6) / ((1 : Rat) - (q11EdgeS002G030082E0LogY ^ 2))))) + ((q11EdgeS002G030082E0LogK : Rat) * L2.lo))) = N3.frac (1921396662022) 1099511627776 := root129_rdn_cert (1921396662022 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (41631805090419714482279472941256231756370756981721974918740765827037634059886344593264557726485099002449394340263688306702904432449437824177141978758119424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1921396662316 : Int)-1) * 41631805090419714482279472941256231756370756981721974918740765827037634059886344593264557726485099002449394340263688306702904432449437824177141978758119424000000000000000000000 < (72751582908395569629322266190118046066075067805833496998546043401642696217511077967962655391679171388999953171840358781040457912963787211807450764886226455726282865663363352571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9566870915826316010782955817868352250974923139119683027384403897098162122602162631394679985623117682064999463194427970464194424026268283305823797990163371342577832284804612095 rfl
  have hInt119 : (72751582908395569629322266190118046066075067805833496998546043401642696217511077967962655391679171388999953171840358781040457912963787211807450764886226455726282865663363352571 : Int) * 1099511627776 ≤ (1921396662316 : Int) * 41631805090419714482279472941256231756370756981721974918740765827037634059886344593264557726485099002449394340263688306702904432449437824177141978758119424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32064934174593398471496517123387879505395833842602291891356361929939471937284181961869877740861981320384394877069260336238710008423169540871318180767956052657422167715195387904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082E0LogY) * q11EdgeS002G030082E0LogP6) / ((1 : Rat) - (q11EdgeS002G030082E0LogY ^ 2))))) + ((q11EdgeS002G030082E0LogUp - q11EdgeS002G030082E0LogDown) / q11EdgeS002G030082E0LogDown)) + ((q11EdgeS002G030082E0LogK : Rat) * L2.hi))) = N3.frac (1921396662316) 1099511627776 := root129_rup_cert (1921396662316 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G030082E0LogPositive.lo = N3.frac (960698331011) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G030082E0LogPositive.hi = N3.frac (480349165579) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1921396662022 : Int) * 549755813888 = (960698331011 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G030082E0LogY) * q11EdgeS002G030082E0LogP6) / ((1 : Rat) - (q11EdgeS002G030082E0LogY ^ 2))))) + ((q11EdgeS002G030082E0LogK : Rat) * L2.lo))) = q11EdgeS002G030082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1921396662316 : Int) * 274877906944 = (480349165579 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G030082E0LogY * q11EdgeS002G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G030082E0LogY) * q11EdgeS002G030082E0LogP6) / ((1 : Rat) - (q11EdgeS002G030082E0LogY ^ 2))))) + ((q11EdgeS002G030082E0LogUp - q11EdgeS002G030082E0LogDown) / q11EdgeS002G030082E0LogDown)) + ((q11EdgeS002G030082E0LogK : Rat) * L2.hi))) = q11EdgeS002G030082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G030082E0LogValue : QI := ⟨((960698331011 : Rat) / 549755813888), ((480349165579 : Rat) / 274877906944)⟩
theorem q11EdgeS002G030082E0LogValue_exact : logI q11EdgeS002G030082E0LogArgument = q11EdgeS002G030082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G030082E0LogArgument q11EdgeS002G030082E0LogK q11EdgeS002G030082E0LogPositive q11EdgeS002G030082E0LogValue q11EdgeS002G030082E0LogK_exact q11EdgeS002G030082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082E0LogArgument = N3.frac (568690828253178111808650719373250906100561) (99071007685206487618886951142414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99071007685206487618886951142414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99071007685206487618886951142414024999999 rfl
  have hInt7 : (0 : Int) * 99071007685206487618886951142414025000000 < (568690828253178111808650719373250906100561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568690828253178111808650719373250906100560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G030082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082E0LogPositive.lo = N3.frac (960698331011) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G030082E0LogPositive.hi = N3.frac (480349165579) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G030082E0LogValue.lo = N3.frac (960698331011) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G030082E0LogValue.hi = N3.frac (480349165579) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (960698331011 : Int) * 549755813888 = (960698331011 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G030082E0LogPositive.lo = q11EdgeS002G030082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (480349165579 : Int) * 274877906944 = (480349165579 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G030082E0LogPositive.hi = q11EdgeS002G030082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G030082E0AtanMagnitude : Rat := ((751661227978841587081 : Rat) / 60796600287500000000)
def q11EdgeS002G030082E0AtanReduced : Rat := ((60796600287500000000 : Rat) / 751661227978841587081)
def q11EdgeS002G030082E0AtanRatio : Rat := ((60796600287500000000 : Rat) / 751661227978841587081)
def q11EdgeS002G030082E0AtanDown : Rat := ((44465888659 : Rat) / 549755813888)
def q11EdgeS002G030082E0AtanUp : Rat := ((88931777319 : Rat) / 1099511627776)
def q11EdgeS002G030082E0AtanIndex : Nat := 0
theorem q11EdgeS002G030082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G030082E0AtanArgument = q11EdgeS002G030082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G030082E0AtanArgument = N3.frac (751661227978841587081) (60796600287500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (0 : Int) * 60796600287500000000 ≤ (751661227978841587081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751661227978841587081 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G030082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G030082E0AtanMagnitude = N3.frac (751661227978841587081) (60796600287500000000) := rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751661227978841587081 : Int) * 60796600287500000000 = (751661227978841587081 : Int) * 60796600287500000000 := rfl
  have hBridge11 : q11EdgeS002G030082E0AtanArgument = q11EdgeS002G030082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G030082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G030082E0AtanMagnitude = q11EdgeS002G030082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G030082E0AtanMagnitude = N3.frac (751661227978841587081) (60796600287500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt5 : (1 : Int) * 60796600287500000000 < (751661227978841587081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 690864627691341587080 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G030082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60796600287500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (751661227978841587081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (751661227978841587081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60796600287500000000 * (751661227978841587081 : Int) = (60796600287500000000 : Int) * 1 * (751661227978841587081 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G030082E0AtanMagnitude) = N3.frac (60796600287500000000) (751661227978841587081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G030082E0AtanReduced = N3.frac (60796600287500000000) (751661227978841587081) := rfl
  have hInt14 : (751661227978841587081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (751661227978841587081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60796600287500000000 : Int) * 751661227978841587081 = (60796600287500000000 : Int) * 751661227978841587081 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G030082E0AtanMagnitude) = q11EdgeS002G030082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G030082E0AtanIndex_exact : atIdx q11EdgeS002G030082E0AtanReduced = q11EdgeS002G030082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G030082E0AtanReduced = N3.frac (60796600287500000000) (751661227978841587081) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (751661227978841587081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751661227978841587080 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (60796600287500000000 : Int) * 8 < (1 : Int) * 751661227978841587081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 265288425678841587080 rfl
  have hBridge13 : q11EdgeS002G030082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G030082E0AtanIndex]
theorem q11EdgeS002G030082E0AtanRatio_exact : (q11EdgeS002G030082E0AtanReduced - (q11EdgeS002G030082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G030082E0AtanReduced * ((q11EdgeS002G030082E0AtanIndex : Rat) / 4)) = q11EdgeS002G030082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G030082E0AtanReduced = N3.frac (60796600287500000000) (751661227978841587081) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G030082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G030082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G030082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G030082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (751661227978841587081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (751661227978841587081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60796600287500000000 : Int) * 1 - (0 : Int) * 751661227978841587081) * (751661227978841587081 : Int) = (60796600287500000000 : Int) * 751661227978841587081 * 1 := rfl
  have hBridge16 : (q11EdgeS002G030082E0AtanReduced - ((q11EdgeS002G030082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (60796600287500000000) (751661227978841587081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (751661227978841587081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60796600287500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 751661227978841587081 * 1 := rfl
  have hBridge22 : (q11EdgeS002G030082E0AtanReduced * ((q11EdgeS002G030082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G030082E0AtanReduced * ((q11EdgeS002G030082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (751661227978841587081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (751661227978841587081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (60796600287500000000 : Int) * 1 * (751661227978841587081 : Int) = (60796600287500000000 : Int) * 751661227978841587081 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082E0AtanReduced - ((q11EdgeS002G030082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082E0AtanReduced * ((q11EdgeS002G030082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (60796600287500000000) (751661227978841587081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G030082E0AtanRatio = N3.frac (60796600287500000000) (751661227978841587081) := rfl
  have hInt35 : (751661227978841587081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (751661227978841587081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (60796600287500000000 : Int) * 751661227978841587081 = (60796600287500000000 : Int) * 751661227978841587081 := rfl
  have hBridge38 : ((q11EdgeS002G030082E0AtanReduced - ((q11EdgeS002G030082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G030082E0AtanReduced * ((q11EdgeS002G030082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G030082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G030082E0AtanDown_exact : rdn q11EdgeS002G030082E0AtanRatio = q11EdgeS002G030082E0AtanDown := by
  have hBridge1 : q11EdgeS002G030082E0AtanRatio = N3.frac (60796600287500000000) (751661227978841587081) := rfl
  have hInt2 : 0 < (751661227978841587081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88931777318 : Int) * 751661227978841587081 ≤ (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 167183347714802371242 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 < ((88931777318 : Int)+1) * 751661227978841587081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584477880264039215838 rfl
  have hBridge5 : (rdn q11EdgeS002G030082E0AtanRatio) = N3.frac (88931777318) 1099511627776 := root129_rdn_cert (88931777318 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88931777318 : Int) * 549755813888 = (44465888659 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G030082E0AtanRatio) = q11EdgeS002G030082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G030082E0AtanUp_exact : rup q11EdgeS002G030082E0AtanRatio = q11EdgeS002G030082E0AtanUp := by
  have hBridge1 : q11EdgeS002G030082E0AtanRatio = N3.frac (60796600287500000000) (751661227978841587081) := rfl
  have hInt2 : 0 < (751661227978841587081 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88931777319 : Int)-1) * 751661227978841587081 < (60796600287500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167183347714802371241 rfl
  have hInt4 : (60796600287500000000 : Int) * 1099511627776 ≤ (88931777319 : Int) * 751661227978841587081 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584477880264039215839 rfl
  have hBridge5 : (rup q11EdgeS002G030082E0AtanRatio) = N3.frac (88931777319) 1099511627776 := root129_rup_cert (88931777319 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G030082E0AtanUp = N3.frac (88931777319) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88931777319 : Int) * 1099511627776 = (88931777319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G030082E0AtanRatio) = q11EdgeS002G030082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G030082E0AtanH0 : Rat := ((8718808969694035246708500468964090552373888819494356044848776601839530951645876269697386784324865050179518997025377252717 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G030082E0AtanH1 : Rat := ((9599321256375765536123875196854698773446989858966237032371640277284161824719844051936288757640603 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G030082E0AtanH2 : Rat := ((19042693133633326183844483558357892243268752795803626355097272261698959517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G030082E0AtanH3 : Rat := ((8997274270428374428866904395924962986701293925679 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G030082E0AtanH4 : Rat := ((3306751066652118967077455 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G030082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G030082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G030082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G030082E0AtanP1 : Rat := ((1977215254234584818281 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G030082E0AtanP2 : Rat := ((3909380161577933878179052553715929791794961 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G030082E0AtanP3 : Rat := ((7729686090073956808534106489506857401624241311038269090996482041 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G030082E0AtanP4 : Rat := ((15283253247739112396779965286093965472925923273225226706669363905950442206798264991521 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G030082E0AtanP5 : Rat := ((30218281455760033229197230600950325136598300574611543958458538369091296521954196901642865477196037790795401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G030082E0AtanP6 : Rat := ((59748047051082813928379222054568323720374178014675688681944431311571433238031131904949123888959179896649288524813801838035525681 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G030082E0AtanH6_exact : hsum (-q11EdgeS002G030082E0AtanDown ^ 2) 6 0 = q11EdgeS002G030082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44465888659 : Int) * (44465888659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0AtanDown ^ 2) = (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) := pow_two q11EdgeS002G030082E0AtanDown
  have hBridge8 : (q11EdgeS002G030082E0AtanDown ^ 2) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E0AtanDown ^ 2)) = N3.frac (-1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G030082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G030082E0AtanH5_exact : hsum (-q11EdgeS002G030082E0AtanDown ^ 2) 5 1 = q11EdgeS002G030082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44465888659 : Int) * (44465888659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0AtanDown ^ 2) = (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) := pow_two q11EdgeS002G030082E0AtanDown
  have hBridge8 : (q11EdgeS002G030082E0AtanDown ^ 2) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E0AtanDown ^ 2)) = N3.frac (-1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1977215254234584818281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH6)) = q11EdgeS002G030082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082E0AtanDown ^ 2) 5 0 q11EdgeS002G030082E0AtanH6 q11EdgeS002G030082E0AtanH5 q11EdgeS002G030082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_46048741cd1b61b1 : q11EdgeS002G030082E0AtanH4 = N3.frac (3306751066652118967077455) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanH4_exact : hsum (-q11EdgeS002G030082E0AtanDown ^ 2) 4 2 = q11EdgeS002G030082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44465888659 : Int) * (44465888659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0AtanDown ^ 2) = (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) := pow_two q11EdgeS002G030082E0AtanDown
  have hBridge8 : (q11EdgeS002G030082E0AtanDown ^ 2) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E0AtanDown ^ 2)) = N3.frac (-1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E0AtanH4 = N3.frac (3306751066652118967077455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46048741cd1b61b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1977215254234584818281 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1977215254234584818281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH5) = N3.frac (-1977215254234584818281) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1977215254234584818281 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3306751066652118967077455 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH5)) = N3.frac (3306751066652118967077455) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3306751066652118967077455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3306751066652118967077455 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH5)) = q11EdgeS002G030082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082E0AtanDown ^ 2) 4 1 q11EdgeS002G030082E0AtanH5 q11EdgeS002G030082E0AtanH4 q11EdgeS002G030082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7d11910e944d3824 : q11EdgeS002G030082E0AtanH3 = N3.frac (8997274270428374428866904395924962986701293925679) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanH3_exact : hsum (-q11EdgeS002G030082E0AtanDown ^ 2) 3 3 = q11EdgeS002G030082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44465888659 : Int) * (44465888659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0AtanDown ^ 2) = (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) := pow_two q11EdgeS002G030082E0AtanDown
  have hBridge8 : (q11EdgeS002G030082E0AtanDown ^ 2) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E0AtanDown ^ 2)) = N3.frac (-1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E0AtanH3 = N3.frac (8997274270428374428866904395924962986701293925679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7d11910e944d3824
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082E0AtanH4 = N3.frac (3306751066652118967077455) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_46048741cd1b61b1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1977215254234584818281 : Int) * (3306751066652118967077455 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6538158650941053931199358072434028202826954855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH4) = N3.frac (-6538158650941053931199358072434028202826954855) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6538158650941053931199358072434028202826954855 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8997274270428374428866904395924962986701293925679 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH4)) = N3.frac (8997274270428374428866904395924962986701293925679) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8997274270428374428866904395924962986701293925679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8997274270428374428866904395924962986701293925679 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH4)) = q11EdgeS002G030082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082E0AtanDown ^ 2) 3 2 q11EdgeS002G030082E0AtanH4 q11EdgeS002G030082E0AtanH3 q11EdgeS002G030082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_52afbb0e34b3e7bc : q11EdgeS002G030082E0AtanH2 = N3.frac (19042693133633326183844483558357892243268752795803626355097272261698959517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanH2_exact : hsum (-q11EdgeS002G030082E0AtanDown ^ 2) 2 4 = q11EdgeS002G030082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44465888659 : Int) * (44465888659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0AtanDown ^ 2) = (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) := pow_two q11EdgeS002G030082E0AtanDown
  have hBridge8 : (q11EdgeS002G030082E0AtanDown ^ 2) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E0AtanDown ^ 2)) = N3.frac (-1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E0AtanH2 = N3.frac (19042693133633326183844483558357892243268752795803626355097272261698959517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_52afbb0e34b3e7bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082E0AtanH3 = N3.frac (8997274270428374428866904395924962986701293925679) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7d11910e944d3824
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1977215254234584818281 : Int) * (8997274270428374428866904395924962986701293925679 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-17789547934023326984931938374804462185144255010537035162648977334537799 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH3) = N3.frac (-17789547934023326984931938374804462185144255010537035162648977334537799) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-17789547934023326984931938374804462185144255010537035162648977334537799 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19042693133633326183844483558357892243268752795803626355097272261698959517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH3)) = N3.frac (19042693133633326183844483558357892243268752795803626355097272261698959517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19042693133633326183844483558357892243268752795803626355097272261698959517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19042693133633326183844483558357892243268752795803626355097272261698959517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH3)) = q11EdgeS002G030082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082E0AtanDown ^ 2) 2 3 q11EdgeS002G030082E0AtanH3 q11EdgeS002G030082E0AtanH2 q11EdgeS002G030082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec254bdeea72932e : q11EdgeS002G030082E0AtanH1 = N3.frac (9599321256375765536123875196854698773446989858966237032371640277284161824719844051936288757640603) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanH1_exact : hsum (-q11EdgeS002G030082E0AtanDown ^ 2) 1 5 = q11EdgeS002G030082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44465888659 : Int) * (44465888659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0AtanDown ^ 2) = (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) := pow_two q11EdgeS002G030082E0AtanDown
  have hBridge8 : (q11EdgeS002G030082E0AtanDown ^ 2) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E0AtanDown ^ 2)) = N3.frac (-1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E0AtanH1 = N3.frac (9599321256375765536123875196854698773446989858966237032371640277284161824719844051936288757640603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ec254bdeea72932e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082E0AtanH2 = N3.frac (19042693133633326183844483558357892243268752795803626355097272261698959517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_52afbb0e34b3e7bc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1977215254234584818281 : Int) * (19042693133633326183844483558357892243268752795803626355097272261698959517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-37651503345527999681789141527460181108180935260067457037863851757493578704530304612622220530277 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH2) = N3.frac (-37651503345527999681789141527460181108180935260067457037863851757493578704530304612622220530277) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-37651503345527999681789141527460181108180935260067457037863851757493578704530304612622220530277 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9599321256375765536123875196854698773446989858966237032371640277284161824719844051936288757640603 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH2)) = N3.frac (9599321256375765536123875196854698773446989858966237032371640277284161824719844051936288757640603) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9599321256375765536123875196854698773446989858966237032371640277284161824719844051936288757640603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9599321256375765536123875196854698773446989858966237032371640277284161824719844051936288757640603 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH2)) = q11EdgeS002G030082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082E0AtanDown ^ 2) 1 4 q11EdgeS002G030082E0AtanH2 q11EdgeS002G030082E0AtanH1 q11EdgeS002G030082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_54552c9fef3a2d7f : q11EdgeS002G030082E0AtanH0 = N3.frac (8718808969694035246708500468964090552373888819494356044848776601839530951645876269697386784324865050179518997025377252717) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanH0_exact : hsum (-q11EdgeS002G030082E0AtanDown ^ 2) 0 6 = q11EdgeS002G030082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44465888659 : Int) * (44465888659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G030082E0AtanDown ^ 2) = (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) := pow_two q11EdgeS002G030082E0AtanDown
  have hBridge8 : (q11EdgeS002G030082E0AtanDown ^ 2) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G030082E0AtanDown ^ 2)) = N3.frac (-1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G030082E0AtanH0 = N3.frac (8718808969694035246708500468964090552373888819494356044848776601839530951645876269697386784324865050179518997025377252717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_54552c9fef3a2d7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G030082E0AtanH1 = N3.frac (9599321256375765536123875196854698773446989858966237032371640277284161824719844051936288757640603) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ec254bdeea72932e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1977215254234584818281 : Int) * (9599321256375765536123875196854698773446989858966237032371640277284161824719844051936288757640603 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-18979924418404463406499463643757245040594161124061408235436943486000308401345155489840900358413842325758826105062263443 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH1) = N3.frac (-18979924418404463406499463643757245040594161124061408235436943486000308401345155489840900358413842325758826105062263443) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-18979924418404463406499463643757245040594161124061408235436943486000308401345155489840900358413842325758826105062263443 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8718808969694035246708500468964090552373888819494356044848776601839530951645876269697386784324865050179518997025377252717 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH1)) = N3.frac (8718808969694035246708500468964090552373888819494356044848776601839530951645876269697386784324865050179518997025377252717) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8718808969694035246708500468964090552373888819494356044848776601839530951645876269697386784324865050179518997025377252717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8718808969694035246708500468964090552373888819494356044848776601839530951645876269697386784324865050179518997025377252717 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G030082E0AtanDown ^ 2)) * q11EdgeS002G030082E0AtanH1)) = q11EdgeS002G030082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G030082E0AtanDown ^ 2) 0 5 q11EdgeS002G030082E0AtanH1 q11EdgeS002G030082E0AtanH0 q11EdgeS002G030082E0AtanH1_exact hBridge33
theorem q11EdgeS002G030082E0AtanP0_exact : (q11EdgeS002G030082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G030082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G030082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G030082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6d93017b2756b8a9 : q11EdgeS002G030082E0AtanP1 = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanP1_exact : (q11EdgeS002G030082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G030082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G030082E0AtanP1 = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d93017b2756b8a9
  have hBridge2 : q11EdgeS002G030082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44465888659 : Int) * (44465888659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E0AtanDown ^ 2) = (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) := pow_two q11EdgeS002G030082E0AtanDown
  have hBridge10 : (q11EdgeS002G030082E0AtanDown ^ 2) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1977215254234584818281 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E0AtanP0 * (q11EdgeS002G030082E0AtanDown ^ 2)) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1977215254234584818281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1977215254234584818281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082E0AtanP0 * (q11EdgeS002G030082E0AtanDown ^ 2)) = q11EdgeS002G030082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E0AtanDown ^ 2) 0 q11EdgeS002G030082E0AtanP0 q11EdgeS002G030082E0AtanP1 q11EdgeS002G030082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6dd5ad52ac066aed : q11EdgeS002G030082E0AtanP2 = N3.frac (3909380161577933878179052553715929791794961) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanP2_exact : (q11EdgeS002G030082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G030082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G030082E0AtanP2 = N3.frac (3909380161577933878179052553715929791794961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6dd5ad52ac066aed
  have hBridge2 : q11EdgeS002G030082E0AtanP1 = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6d93017b2756b8a9
  have hBridge3 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44465888659 : Int) * (44465888659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E0AtanDown ^ 2) = (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) := pow_two q11EdgeS002G030082E0AtanDown
  have hBridge10 : (q11EdgeS002G030082E0AtanDown ^ 2) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1977215254234584818281 : Int) * (1977215254234584818281 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3909380161577933878179052553715929791794961 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E0AtanP1 * (q11EdgeS002G030082E0AtanDown ^ 2)) = N3.frac (3909380161577933878179052553715929791794961) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3909380161577933878179052553715929791794961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3909380161577933878179052553715929791794961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082E0AtanP1 * (q11EdgeS002G030082E0AtanDown ^ 2)) = q11EdgeS002G030082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E0AtanDown ^ 2) 1 q11EdgeS002G030082E0AtanP1 q11EdgeS002G030082E0AtanP2 q11EdgeS002G030082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4063c4ce9d33cfe2 : q11EdgeS002G030082E0AtanP3 = N3.frac (7729686090073956808534106489506857401624241311038269090996482041) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanP3_exact : (q11EdgeS002G030082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G030082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G030082E0AtanP3 = N3.frac (7729686090073956808534106489506857401624241311038269090996482041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4063c4ce9d33cfe2
  have hBridge2 : q11EdgeS002G030082E0AtanP2 = N3.frac (3909380161577933878179052553715929791794961) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6dd5ad52ac066aed
  have hBridge3 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44465888659 : Int) * (44465888659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E0AtanDown ^ 2) = (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) := pow_two q11EdgeS002G030082E0AtanDown
  have hBridge10 : (q11EdgeS002G030082E0AtanDown ^ 2) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3909380161577933878179052553715929791794961 : Int) * (1977215254234584818281 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7729686090073956808534106489506857401624241311038269090996482041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E0AtanP2 * (q11EdgeS002G030082E0AtanDown ^ 2)) = N3.frac (7729686090073956808534106489506857401624241311038269090996482041) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7729686090073956808534106489506857401624241311038269090996482041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7729686090073956808534106489506857401624241311038269090996482041 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082E0AtanP2 * (q11EdgeS002G030082E0AtanDown ^ 2)) = q11EdgeS002G030082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E0AtanDown ^ 2) 2 q11EdgeS002G030082E0AtanP2 q11EdgeS002G030082E0AtanP3 q11EdgeS002G030082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b7c16c351f35fee3 : q11EdgeS002G030082E0AtanP4 = N3.frac (15283253247739112396779965286093965472925923273225226706669363905950442206798264991521) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanP4_exact : (q11EdgeS002G030082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G030082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G030082E0AtanP4 = N3.frac (15283253247739112396779965286093965472925923273225226706669363905950442206798264991521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b7c16c351f35fee3
  have hBridge2 : q11EdgeS002G030082E0AtanP3 = N3.frac (7729686090073956808534106489506857401624241311038269090996482041) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4063c4ce9d33cfe2
  have hBridge3 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44465888659 : Int) * (44465888659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E0AtanDown ^ 2) = (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) := pow_two q11EdgeS002G030082E0AtanDown
  have hBridge10 : (q11EdgeS002G030082E0AtanDown ^ 2) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7729686090073956808534106489506857401624241311038269090996482041 : Int) * (1977215254234584818281 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (15283253247739112396779965286093965472925923273225226706669363905950442206798264991521 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E0AtanP3 * (q11EdgeS002G030082E0AtanDown ^ 2)) = N3.frac (15283253247739112396779965286093965472925923273225226706669363905950442206798264991521) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15283253247739112396779965286093965472925923273225226706669363905950442206798264991521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (15283253247739112396779965286093965472925923273225226706669363905950442206798264991521 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082E0AtanP3 * (q11EdgeS002G030082E0AtanDown ^ 2)) = q11EdgeS002G030082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E0AtanDown ^ 2) 3 q11EdgeS002G030082E0AtanP3 q11EdgeS002G030082E0AtanP4 q11EdgeS002G030082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bb018915f821d85f : q11EdgeS002G030082E0AtanP5 = N3.frac (30218281455760033229197230600950325136598300574611543958458538369091296521954196901642865477196037790795401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanP5_exact : (q11EdgeS002G030082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G030082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G030082E0AtanP5 = N3.frac (30218281455760033229197230600950325136598300574611543958458538369091296521954196901642865477196037790795401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bb018915f821d85f
  have hBridge2 : q11EdgeS002G030082E0AtanP4 = N3.frac (15283253247739112396779965286093965472925923273225226706669363905950442206798264991521) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_b7c16c351f35fee3
  have hBridge3 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44465888659 : Int) * (44465888659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E0AtanDown ^ 2) = (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) := pow_two q11EdgeS002G030082E0AtanDown
  have hBridge10 : (q11EdgeS002G030082E0AtanDown ^ 2) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15283253247739112396779965286093965472925923273225226706669363905950442206798264991521 : Int) * (1977215254234584818281 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (30218281455760033229197230600950325136598300574611543958458538369091296521954196901642865477196037790795401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E0AtanP4 * (q11EdgeS002G030082E0AtanDown ^ 2)) = N3.frac (30218281455760033229197230600950325136598300574611543958458538369091296521954196901642865477196037790795401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30218281455760033229197230600950325136598300574611543958458538369091296521954196901642865477196037790795401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (30218281455760033229197230600950325136598300574611543958458538369091296521954196901642865477196037790795401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082E0AtanP4 * (q11EdgeS002G030082E0AtanDown ^ 2)) = q11EdgeS002G030082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E0AtanDown ^ 2) 4 q11EdgeS002G030082E0AtanP4 q11EdgeS002G030082E0AtanP5 q11EdgeS002G030082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_91fc2b13900abfbc : q11EdgeS002G030082E0AtanP6 = N3.frac (59748047051082813928379222054568323720374178014675688681944431311571433238031131904949123888959179896649288524813801838035525681) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanP6_exact : (q11EdgeS002G030082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G030082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G030082E0AtanP6 = N3.frac (59748047051082813928379222054568323720374178014675688681944431311571433238031131904949123888959179896649288524813801838035525681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_91fc2b13900abfbc
  have hBridge2 : q11EdgeS002G030082E0AtanP5 = N3.frac (30218281455760033229197230600950325136598300574611543958458538369091296521954196901642865477196037790795401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bb018915f821d85f
  have hBridge3 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44465888659 : Int) * (44465888659 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1977215254234584818281 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G030082E0AtanDown ^ 2) = (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanDown) := pow_two q11EdgeS002G030082E0AtanDown
  have hBridge10 : (q11EdgeS002G030082E0AtanDown ^ 2) = N3.frac (1977215254234584818281) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30218281455760033229197230600950325136598300574611543958458538369091296521954196901642865477196037790795401 : Int) * (1977215254234584818281 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (59748047051082813928379222054568323720374178014675688681944431311571433238031131904949123888959179896649288524813801838035525681 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G030082E0AtanP5 * (q11EdgeS002G030082E0AtanDown ^ 2)) = N3.frac (59748047051082813928379222054568323720374178014675688681944431311571433238031131904949123888959179896649288524813801838035525681) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59748047051082813928379222054568323720374178014675688681944431311571433238031131904949123888959179896649288524813801838035525681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (59748047051082813928379222054568323720374178014675688681944431311571433238031131904949123888959179896649288524813801838035525681 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G030082E0AtanP5 * (q11EdgeS002G030082E0AtanDown ^ 2)) = q11EdgeS002G030082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G030082E0AtanDown ^ 2) 5 q11EdgeS002G030082E0AtanP5 q11EdgeS002G030082E0AtanP6 q11EdgeS002G030082E0AtanP5_exact hBridge19
def q11EdgeS002G030082E0AtanSeries : QI := ⟨((1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981 : Rat) / (45045 * 2 ^ 507)), ((1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G030082E0AtanShifted : QI := ⟨((1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981 : Rat) / (45045 * 2 ^ 507)), ((1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G030082E0AtanPositive : QI := ⟨((536409789312629496430145862196500980177753641655573919008995971161303797230713957122165893371243649328070601837200697386250520024625175748725898339096987138608182854788721 : Rat) / (859165191650390625 * 2 ^ 507)), ((536409789312957252102555449700789152920156432597751864525601503127452482793389861617961509250809399913618122071356731490384443992767082039442302159835742003286676306024847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G030082E0AtanValue : QI := ⟨((819185111703 : Rat) / 549755813888), ((102398138963 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_26767f978d07e353 : q11EdgeS002G030082E0AtanSeries.lo = N3.frac (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bc1aa5a8afc326dd : q11EdgeS002G030082E0AtanSeries.hi = N3.frac (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanSeries_exact : atser q11EdgeS002G030082E0AtanRatio = q11EdgeS002G030082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G030082E0AtanRatio q11EdgeS002G030082E0AtanDown q11EdgeS002G030082E0AtanUp q11EdgeS002G030082E0AtanH0 q11EdgeS002G030082E0AtanP6 q11EdgeS002G030082E0AtanSeries
    q11EdgeS002G030082E0AtanDown_exact q11EdgeS002G030082E0AtanUp_exact q11EdgeS002G030082E0AtanH0_exact q11EdgeS002G030082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082E0AtanDown = N3.frac (44465888659) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G030082E0AtanUp = N3.frac (88931777319) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G030082E0AtanH0 = N3.frac (8718808969694035246708500468964090552373888819494356044848776601839530951645876269697386784324865050179518997025377252717) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_54552c9fef3a2d7f
  have hBridge7 : q11EdgeS002G030082E0AtanP6 = N3.frac (59748047051082813928379222054568323720374178014675688681944431311571433238031131904949123888959179896649288524813801838035525681) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_91fc2b13900abfbc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44465888659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44465888659 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G030082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (44465888659 : Int) * (8718808969694035246708500468964090552373888819494356044848776601839530951645876269697386784324865050179518997025377252717 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (387689588885505476576561778081806535571051148386480984569149310869760957880669847004854256375047495806482939683905777116785427236503 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanH0) = N3.frac (387689588885505476576561778081806535571051148386480984569149310869760957880669847004854256375047495806482939683905777116785427236503) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44465888659 : Int) * (59748047051082813928379222054568323720374178014675688681944431311571433238031131904949123888959179896649288524813801838035525681 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2656750007766141689527724888207472304858426849419214840925487546325408688687344155661210313906055972680358390715936871236577236217881151779 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanP6) = N3.frac (2656750007766141689527724888207472304858426849419214840925487546325408688687344155661210313906055972680358390715936871236577236217881151779) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2656750007766141689527724888207472304858426849419214840925487546325408688687344155661210313906055972680358390715936871236577236217881151779 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2656750007766141689527724888207472304858426849419214840925487546325408688687344155661210313906055972680358390715936871236577236217881151779 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanP6) / (13 : Rat)) = N3.frac (2656750007766141689527724888207472304858426849419214840925487546325408688687344155661210313906055972680358390715936871236577236217881151779) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((387689588885505476576561778081806535571051148386480984569149310869760957880669847004854256375047495806482939683905777116785427236503 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2656750007766141689527724888207472304858426849419214840925487546325408688687344155661210313906055972680358390715936871236577236217881151779 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanH0) - ((q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanP6) / (13 : Rat))) = N3.frac (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((387689588885505476576561778081806535571051148386480984569149310869760957880669847004854256375047495806482939683905777116785427236503 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2656750007766141689527724888207472304858426849419214840925487546325408688687344155661210313906055972680358390715936871236577236217881151779 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1523235850498281302702862424913800406125087949366829198593994896348183147310091683818017662131809757707138724628039857531344602062364564546937769016922827451 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanH0) + ((q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanP6) / (13 : Rat))) = N3.frac (1523235850498281302702862424913800406125087949366829198593994896348183147310091683818017662131809757707138724628039857531344602062364564546937769016922827451) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((88931777319 : Int) * 549755813888 - (44465888659 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G030082E0AtanUp - q11EdgeS002G030082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1523235850498281302702862424913800406125087949366829198593994896348183147310091683818017662131809757707138724628039857531344602062364564546937769016922827451 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanH0) + ((q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G030082E0AtanUp - q11EdgeS002G030082E0AtanDown)) = N3.frac (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G030082E0AtanSeries.lo = N3.frac (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26767f978d07e353
  have hBridge52 : q11EdgeS002G030082E0AtanSeries.hi = N3.frac (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc1aa5a8afc326dd
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanH0) - ((q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanP6) / (13 : Rat))) = q11EdgeS002G030082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanH0) + ((q11EdgeS002G030082E0AtanDown * q11EdgeS002G030082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G030082E0AtanUp - q11EdgeS002G030082E0AtanDown)) = q11EdgeS002G030082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1b72d3cf2cc534f8 : q11EdgeS002G030082E0AtanShifted.lo = N3.frac (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c10bed9175b99e4f : q11EdgeS002G030082E0AtanShifted.hi = N3.frac (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanShifted_exact : atanS q11EdgeS002G030082E0AtanReduced = q11EdgeS002G030082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G030082E0AtanReduced q11EdgeS002G030082E0AtanRatio q11EdgeS002G030082E0AtanIndex q11EdgeS002G030082E0AtanSeries q11EdgeS002G030082E0AtanShifted
    q11EdgeS002G030082E0AtanIndex_exact q11EdgeS002G030082E0AtanRatio_exact q11EdgeS002G030082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082E0AtanSeries.lo = N3.frac (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_26767f978d07e353
  have hBridge5 : q11EdgeS002G030082E0AtanSeries.hi = N3.frac (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bc1aa5a8afc326dd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G030082E0AtanSeries.lo) = N3.frac (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G030082E0AtanSeries.hi) = N3.frac (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G030082E0AtanShifted.lo = N3.frac (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b72d3cf2cc534f8
  have hBridge17 : q11EdgeS002G030082E0AtanShifted.hi = N3.frac (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c10bed9175b99e4f
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G030082E0AtanSeries.lo) = q11EdgeS002G030082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G030082E0AtanSeries.hi) = q11EdgeS002G030082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G030082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d2ecb1aa7c779aa9 : q11EdgeS002G030082E0AtanPositive.lo = N3.frac (536409789312629496430145862196500980177753641655573919008995971161303797230713957122165893371243649328070601837200697386250520024625175748725898339096987138608182854788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b67179266a406b6 : q11EdgeS002G030082E0AtanPositive.hi = N3.frac (536409789312957252102555449700789152920156432597751864525601503127452482793389861617961509250809399913618122071356731490384443992767082039442302159835742003286676306024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G030082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G030082E0AtanPositive_exact : atanP q11EdgeS002G030082E0AtanMagnitude = q11EdgeS002G030082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G030082E0AtanMagnitude q11EdgeS002G030082E0AtanReduced q11EdgeS002G030082E0AtanShifted q11EdgeS002G030082E0AtanPositive
    q11EdgeS002G030082E0AtanReduced_exact q11EdgeS002G030082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082E0AtanMagnitude = N3.frac (751661227978841587081) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (1 : Int) * 60796600287500000000 < (751661227978841587081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 690864627691341587080 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G030082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G030082E0AtanShifted.lo = N3.frac (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1b72d3cf2cc534f8
  have hBridge24 : q11EdgeS002G030082E0AtanShifted.hi = N3.frac (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c10bed9175b99e4f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1523235850515446727928568463739799435326263874201112109157513405319185433106762200172404422673596768011398367675024037720842131521388667826292449291779009211 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (536409789312629496430145862196500980177753641655573919008995971161303797230713957122165893371243649328070601837200697386250520024625175748725898339096987138608182854788721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082E0AtanShifted.hi) = N3.frac (536409789312629496430145862196500980177753641655573919008995971161303797230713957122165893371243649328070601837200697386250520024625175748725898339096987138608182854788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1523235850498262891425308605551891978991612671583756529695928421189335533681395648735805058836811025519663355660149182647696940619846895066690779100540998981 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (536409789312957252102555449700789152920156432597751864525601503127452482793389861617961509250809399913618122071356731490384443992767082039442302159835742003286676306024847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082E0AtanShifted.lo) = N3.frac (536409789312957252102555449700789152920156432597751864525601503127452482793389861617961509250809399913618122071356731490384443992767082039442302159835742003286676306024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G030082E0AtanPositive.lo = N3.frac (536409789312629496430145862196500980177753641655573919008995971161303797230713957122165893371243649328070601837200697386250520024625175748725898339096987138608182854788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2ecb1aa7c779aa9
  have hBridge46 : q11EdgeS002G030082E0AtanPositive.hi = N3.frac (536409789312957252102555449700789152920156432597751864525601503127452482793389861617961509250809399913618122071356731490384443992767082039442302159835742003286676306024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b67179266a406b6
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (536409789312629496430145862196500980177753641655573919008995971161303797230713957122165893371243649328070601837200697386250520024625175748725898339096987138608182854788721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (536409789312629496430145862196500980177753641655573919008995971161303797230713957122165893371243649328070601837200697386250520024625175748725898339096987138608182854788721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G030082E0AtanShifted.hi) = q11EdgeS002G030082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (536409789312957252102555449700789152920156432597751864525601503127452482793389861617961509250809399913618122071356731490384443992767082039442302159835742003286676306024847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (536409789312957252102555449700789152920156432597751864525601503127452482793389861617961509250809399913618122071356731490384443992767082039442302159835742003286676306024847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G030082E0AtanShifted.lo) = q11EdgeS002G030082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G030082E0AtanValue_exact : atanI q11EdgeS002G030082E0AtanArgument = q11EdgeS002G030082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G030082E0AtanArgument q11EdgeS002G030082E0AtanMagnitude q11EdgeS002G030082E0AtanPositive q11EdgeS002G030082E0AtanValue
    q11EdgeS002G030082E0AtanMagnitude_exact q11EdgeS002G030082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082E0AtanArgument = N3.frac (751661227978841587081) (60796600287500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60796600287500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60796600287499999999 rfl
  have hInt7 : (0 : Int) * 60796600287500000000 ≤ (751661227978841587081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751661227978841587081 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G030082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G030082E0AtanPositive.lo = N3.frac (536409789312629496430145862196500980177753641655573919008995971161303797230713957122165893371243649328070601837200697386250520024625175748725898339096987138608182854788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2ecb1aa7c779aa9
  have hBridge10 : q11EdgeS002G030082E0AtanPositive.hi = N3.frac (536409789312957252102555449700789152920156432597751864525601503127452482793389861617961509250809399913618122071356731490384443992767082039442302159835742003286676306024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9b67179266a406b6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1638370223406 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (536409789312629496430145862196500980177753641655573919008995971161303797230713957122165893371243649328070601837200697386250520024625175748725898339096987138608182854788721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 314542118697528384986921584886376979434401718899946372863727055449984927067569278913109128889229492615143352337481895393071776231092580557905612927888465742201263275114496 rfl
  have hInt13 : (536409789312629496430145862196500980177753641655573919008995971161303797230713957122165893371243649328070601837200697386250520024625175748725898339096987138608182854788721 : Int) * 1099511627776 < ((1638370223406 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45442939731870322373293575986667951746259025641093308391826801180606740068779757524187993446757696737546322190169333607441386173959683919846299975586734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G030082E0AtanPositive.lo) = N3.frac (1638370223406) 1099511627776 := root129_rdn_cert (1638370223406 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1638370223408 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (536409789312957252102555449700789152920156432597751864525601503127452482793389861617961509250809399913618122071356731490384443992767082039442302159835742003286676306024847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 314928233152012646655304616197298654533242543969296381794716191479967482436574406421584408887821416119651409218691299306487165691287758205567768134502207210190240871350271 rfl
  have hInt17 : (536409789312957252102555449700789152920156432597751864525601503127452482793389861617961509250809399913618122071356731490384443992767082039442302159835742003286676306024847 : Int) * 1099511627776 ≤ (1638370223408 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45056825277386060704910544675746276647418200571743299460837665150624184699774630015712713448165773233038265308959929694025996713764506272184144768972992789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G030082E0AtanPositive.hi) = N3.frac (1638370223408) 1099511627776 := root129_rup_cert (1638370223408 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G030082E0AtanValue.lo = N3.frac (819185111703) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G030082E0AtanValue.hi = N3.frac (102398138963) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1638370223406 : Int) * 549755813888 = (819185111703 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G030082E0AtanPositive.lo) = q11EdgeS002G030082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1638370223408 : Int) * 68719476736 = (102398138963 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G030082E0AtanPositive.hi) = q11EdgeS002G030082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G030082E0 : EV := ⟨⟨((-15037811633 : Rat) / 1099511627776), ((-939863205 : Rat) / 68719476736)⟩, ⟨((960698331011 : Rat) / 1099511627776), ((480349165579 : Rat) / 549755813888)⟩, ⟨((819185111703 : Rat) / 549755813888), ((102398138963 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS002G030082E0AtU_exact : edge q11EdgeS002G030082E0U q11EdgeS002G030082Y = q11EdgeS002G030082E0 := by
  refine q11Edge082_exact q11EdgeS002G030082E0U q11EdgeS002G030082Y q11EdgeS002G030082E0LogArgument q11EdgeS002G030082E0AtanArgument q11EdgeS002G030082E0LogValue q11EdgeS002G030082E0AtanValue q11EdgeS002G030082E0
    q11EdgeS002G030082E0LogArgument_exact q11EdgeS002G030082E0AtanArgument_exact q11EdgeS002G030082E0LogValue_exact q11EdgeS002G030082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G030082E0U = N3.frac (751661227978841587081) (314755472843930845000) := rfl
  have hBridge5 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := rfl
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
  have hInt17 : 0 < (314755472843930845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314755472843930844999 rfl
  have hInt18 : (0 : Int) * 314755472843930845000 ≤ (751661227978841587081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 751661227978841587081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G030082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62951094568786169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62951094568786168 rfl
  have hInt22 : (0 : Int) * 62951094568786169 ≤ (12159320057500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12159320057500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G030082E0LogValue.lo = N3.frac (960698331011) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G030082E0LogValue.hi = N3.frac (480349165579) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (960698331011 : Int) * (1099511627776 : Int) = (960698331011 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.lo) = N3.frac (960698331011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (480349165579 : Int) * (549755813888 : Int) = (480349165579 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.hi) = N3.frac (480349165579) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G030082E0AtanValue.lo = N3.frac (819185111703) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G030082E0AtanValue.hi = N3.frac (102398138963) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((960698331011 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-138813296765 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.lo) - (1 : Rat)) = N3.frac (-138813296765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (69215460459606993477665030144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (751661227978841587081 : Int) * (-138813296765 : Int) * (69215460459606993477665030144000 : Int) = (-20868114621234251673679688618593 : Int) * 314755472843930845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.lo) - (1 : Rat))) = N3.frac (-20868114621234251673679688618593) (69215460459606993477665030144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (12159320057500000 : Int) * (819185111703 : Int) * (1081491569681359273088516096 : Int) = (311272936235489558841328125 : Int) * 62951094568786169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G030082Y * q11EdgeS002G030082E0AtanValue.lo) = N3.frac (311272936235489558841328125) (1081491569681359273088516096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (69215460459606993477665030144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1081491569681359273088516096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (69215460459606993477665030144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20868114621234251673679688618593 : Int) * 1081491569681359273088516096 + (311272936235489558841328125 : Int) * 69215460459606993477665030144000) * (69215460459606993477665030144000 : Int) = (-946646702162919907834688618593 : Int) * 69215460459606993477665030144000 * 1081491569681359273088516096 := rfl
  have hBridge57 : ((q11EdgeS002G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082E0AtanValue.lo)) = N3.frac (-946646702162919907834688618593) (69215460459606993477665030144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((480349165579 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-69406648309 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.hi) - (1 : Rat)) = N3.frac (-69406648309) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (314755472843930845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (173038651149017483694162575360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (751661227978841587081 : Int) * (-69406648309 : Int) * (173038651149017483694162575360000 : Int) = (-52170286497838528927754364896029 : Int) * 314755472843930845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.hi) - (1 : Rat))) = N3.frac (-52170286497838528927754364896029) (173038651149017483694162575360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62951094568786169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (135186446210169909136064512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (12159320057500000 : Int) * (102398138963 : Int) * (135186446210169909136064512 : Int) = (38909117029483692199140625 : Int) * 62951094568786169 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS002G030082Y * q11EdgeS002G030082E0AtanValue.hi) = N3.frac (38909117029483692199140625) (135186446210169909136064512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (173038651149017483694162575360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (135186446210169909136064512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (173038651149017483694162575360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52170286497838528927754364896029 : Int) * 135186446210169909136064512 + (38909117029483692199140625 : Int) * 173038651149017483694162575360000) * (173038651149017483694162575360000 : Int) = (-2366616700099402912854364896029 : Int) * 173038651149017483694162575360000 * 135186446210169909136064512 := rfl
  have hBridge77 : ((q11EdgeS002G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082E0AtanValue.hi)) = N3.frac (-2366616700099402912854364896029) (173038651149017483694162575360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (69215460459606993477665030144000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-15037811633 : Int) * 69215460459606993477665030144000 ≤ (-946646702162919907834688618593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58995245314151937429448616312832 rfl
  have hInt80 : (-946646702162919907834688618593 : Int) * 1099511627776 < ((-15037811633 : Int)+1) * 69215460459606993477665030144000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10220215145455056048216413831167 rfl
  have hBridge81 : (rdn ((q11EdgeS002G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082E0AtanValue.lo))) = N3.frac (-15037811633) 1099511627776 := root129_rdn_cert (-15037811633 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (173038651149017483694162575360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-15037811280 : Int)-1) * 173038651149017483694162575360000 < (-2366616700099402912854364896029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49558610644132908337101847658495 rfl
  have hInt84 : (-2366616700099402912854364896029 : Int) * 1099511627776 ≤ (-15037811280 : Int) * 173038651149017483694162575360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123480040504884575357060727701504 rfl
  have hBridge85 : (rup ((q11EdgeS002G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082E0AtanValue.hi))) = N3.frac (-15037811280) 1099511627776 := root129_rup_cert (-15037811280 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G030082E0.g.lo = N3.frac (-15037811633) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-15037811633 : Int) * 1099511627776 = (-15037811633 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082E0AtanValue.lo))) = q11EdgeS002G030082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G030082E0.g.hi = N3.frac (-939863205) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-15037811280 : Int) * 68719476736 = (-939863205 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G030082Y * q11EdgeS002G030082E0AtanValue.hi))) = q11EdgeS002G030082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G030082E0.l.lo = N3.frac (960698331011) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (960698331011 : Int) * 1099511627776 = (960698331011 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.lo) = q11EdgeS002G030082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G030082E0.l.hi = N3.frac (480349165579) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (480349165579 : Int) * 549755813888 = (480349165579 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G030082E0LogValue.hi) = q11EdgeS002G030082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G030082E0.a.lo = N3.frac (819185111703) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (819185111703 : Int) * 549755813888 = (819185111703 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G030082E0AtanValue.lo = q11EdgeS002G030082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G030082E0.a.hi = N3.frac (102398138963) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (102398138963 : Int) * 68719476736 = (102398138963 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS002G030082E0AtanValue.hi = q11EdgeS002G030082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G030082E0_exact : edge (q11EdgeS002G030082X) q11EdgeS002G030082Y = q11EdgeS002G030082E0 := by
  rw [q11EdgeS002G030082E0U_exact]
  exact q11EdgeS002G030082E0AtU_exact

end Li2Lean.P0.Q11Data
end
