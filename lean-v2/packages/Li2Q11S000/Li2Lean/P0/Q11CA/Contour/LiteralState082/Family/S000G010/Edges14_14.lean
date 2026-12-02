/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G010.Coordinates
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
def q11EdgeS000G010082E0U : Rat := ((12031951290111412186921 : Rat) / 5000324300190331645000)
def q11EdgeS000G010082E0LogArgument : Rat := ((144776355160754267010026606831574519843460241 : Rat) / 25003243107073929899141173135088406025000000)
def q11EdgeS000G010082E0AtanArgument : Rat := ((12031951290111412186921 : Rat) / 92213410850000000000)
theorem q11EdgeS000G010082E0U_exact : q11EdgeS000G010082X = q11EdgeS000G010082E0U := by
  have hBridge1 : q11EdgeS000G010082X = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : q11EdgeS000G010082E0U = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031951290111412186921 : Int) * 5000324300190331645000 = (12031951290111412186921 : Int) * 5000324300190331645000 := rfl
  have hBridge6 : q11EdgeS000G010082X = q11EdgeS000G010082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G010082E0LogArgument_exact : q11EdgeS000G010082E0U ^ 2 + q11EdgeS000G010082Y ^ 2 = q11EdgeS000G010082E0LogArgument := by
  have hBridge1 : q11EdgeS000G010082E0U = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hInt2 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031951290111412186921 : Int) * (12031951290111412186921 : Int) * (25003243107073929899141173135088406025000000 : Int) = (144767851847613676112304106831574519843460241 : Int) * 5000324300190331645000 * 5000324300190331645000 := rfl
  have hBridge6 : (q11EdgeS000G010082E0U * q11EdgeS000G010082E0U) = N3.frac (144767851847613676112304106831574519843460241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0U ^ 2) = (q11EdgeS000G010082E0U * q11EdgeS000G010082E0U) := pow_two q11EdgeS000G010082E0U
  have hBridge8 : (q11EdgeS000G010082E0U ^ 2) = N3.frac (144767851847613676112304106831574519843460241) (25003243107073929899141173135088406025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt10 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18442682170000000 : Int) * (18442682170000000 : Int) * (1000129724282957195965646925403536241 : Int) = (340132525623635908900000000000000 : Int) * 1000064860038066329 * 1000064860038066329 := rfl
  have hBridge14 : (q11EdgeS000G010082Y * q11EdgeS000G010082Y) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G010082Y ^ 2) = (q11EdgeS000G010082Y * q11EdgeS000G010082Y) := pow_two q11EdgeS000G010082Y
  have hBridge16 : (q11EdgeS000G010082Y ^ 2) = N3.frac (340132525623635908900000000000000) (1000129724282957195965646925403536241) := hBridge15.trans hBridge14
  have hInt17 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000129724282957195965646925403536241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144767851847613676112304106831574519843460241 : Int) * 1000129724282957195965646925403536241 + (340132525623635908900000000000000 : Int) * 25003243107073929899141173135088406025000000) * (25003243107073929899141173135088406025000000 : Int) = (144776355160754267010026606831574519843460241 : Int) * 25003243107073929899141173135088406025000000 * 1000129724282957195965646925403536241 := rfl
  have hBridge21 : ((q11EdgeS000G010082E0U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = N3.frac (144776355160754267010026606831574519843460241) (25003243107073929899141173135088406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G010082E0LogArgument = N3.frac (144776355160754267010026606831574519843460241) (25003243107073929899141173135088406025000000) := rfl
  have hInt23 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144776355160754267010026606831574519843460241 : Int) * 25003243107073929899141173135088406025000000 = (144776355160754267010026606831574519843460241 : Int) * 25003243107073929899141173135088406025000000 := rfl
  have hBridge26 : ((q11EdgeS000G010082E0U ^ 2) + (q11EdgeS000G010082Y ^ 2)) = q11EdgeS000G010082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G010082E0AtanArgument_exact : q11EdgeS000G010082E0U / q11EdgeS000G010082Y = q11EdgeS000G010082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G010082E0U = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge2 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
  have hInt3 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (18442682170000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031951290111412186921 : Int) * 1000064860038066329 * (92213410850000000000 : Int) = (12031951290111412186921 : Int) * 5000324300190331645000 * (18442682170000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G010082E0U / q11EdgeS000G010082Y) = N3.frac (12031951290111412186921) (92213410850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G010082E0AtanArgument = N3.frac (12031951290111412186921) (92213410850000000000) := rfl
  have hInt10 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031951290111412186921 : Int) * 92213410850000000000 = (12031951290111412186921 : Int) * 92213410850000000000 := rfl
  have hBridge13 : (q11EdgeS000G010082E0U / q11EdgeS000G010082Y) = q11EdgeS000G010082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G010082E0LogK : Int := 3
def q11EdgeS000G010082E0LogDown : Rat := ((795813193335 : Rat) / 1099511627776)
def q11EdgeS000G010082E0LogUp : Rat := ((99476649167 : Rat) / 137438953472)
def q11EdgeS000G010082E0LogY : Rat := ((-303698434441 : Rat) / 1895324821111)
theorem q11EdgeS000G010082E0LogK_exact : logRed q11EdgeS000G010082E0LogArgument = q11EdgeS000G010082E0LogK := by
  have hBridge1 : q11EdgeS000G010082E0LogArgument = N3.frac (144776355160754267010026606831574519843460241) (25003243107073929899141173135088406025000000) := rfl
  have hInt2 : (25003243107073929899141173135088406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2283987168947476854604967669494489333066639 : Int) * 144776355160754267010026606831574519843460241 + (13224977901390440109303361096439416605915744 : Int) * 25003243107073929899141173135088406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G010082E0LogArgument.num = (144776355160754267010026606831574519843460241 : Int) ∧ q11EdgeS000G010082E0LogArgument.den = (25003243107073929899141173135088406025000000 : Nat) := N3.canonical hInt2 (-2283987168947476854604967669494489333066639) (13224977901390440109303361096439416605915744) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144776355160754267010026606831574519843460241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144776355160754267010026606831574519843460241 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144776355160754267010026606831574519843460241 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25003243107073929899141173135088406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25003243107073929899141173135088406025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25003243107073929899141173135088406025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100012972428295719596564692540353624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144776355160754267010026606831574519843460241 : Int) * 1 * (100012972428295719596564692540353624100000000 : Int) = (144776355160754267010026606831574519843460241 : Int) * 25003243107073929899141173135088406025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G010082E0LogArgument / pow2z (2 : Int)) = N3.frac (144776355160754267010026606831574519843460241) (100012972428295719596564692540353624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100012972428295719596564692540353624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100012972428295719596564692540353624099999999 rfl
  have hInt41 : (4 : Int) * 100012972428295719596564692540353624100000000 < (144776355160754267010026606831574519843460241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34277175769079922643821050333309063130380722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G010082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G010082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G010082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144776355160754267010026606831574519843460241 : Int) - (Nat.log2 25003243107073929899141173135088406025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G010082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G010082E0LogDown_exact : rdn (q11EdgeS000G010082E0LogArgument / pow2z q11EdgeS000G010082E0LogK) = q11EdgeS000G010082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G010082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G010082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E0LogArgument = N3.frac (144776355160754267010026606831574519843460241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200025944856591439193129385080707248200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144776355160754267010026606831574519843460241 : Int) * 1 * (200025944856591439193129385080707248200000000 : Int) = (144776355160754267010026606831574519843460241 : Int) * 25003243107073929899141173135088406025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E0LogArgument / pow2z q11EdgeS000G010082E0LogK) = N3.frac (144776355160754267010026606831574519843460241) (200025944856591439193129385080707248200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200025944856591439193129385080707248200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795813193335 : Int) * 200025944856591439193129385080707248200000000 ≤ (144776355160754267010026606831574519843460241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102570424424319257551920295806151543247254016 rfl
  have hInt18 : (144776355160754267010026606831574519843460241 : Int) * 1099511627776 < ((795813193335 : Int)+1) * 200025944856591439193129385080707248200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97455520432272181641209089274555704952745983 rfl
  have hBridge19 : (rdn (q11EdgeS000G010082E0LogArgument / pow2z q11EdgeS000G010082E0LogK)) = N3.frac (795813193335) 1099511627776 := root129_rdn_cert (795813193335 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082E0LogDown = N3.frac (795813193335) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795813193335 : Int) * 1099511627776 = (795813193335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G010082E0LogArgument / pow2z q11EdgeS000G010082E0LogK)) = q11EdgeS000G010082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082E0LogUp_exact : rup (q11EdgeS000G010082E0LogArgument / pow2z q11EdgeS000G010082E0LogK) = q11EdgeS000G010082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G010082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G010082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G010082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E0LogArgument = N3.frac (144776355160754267010026606831574519843460241) (25003243107073929899141173135088406025000000) := rfl
  have hInt10 : (25003243107073929899141173135088406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200025944856591439193129385080707248200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144776355160754267010026606831574519843460241 : Int) * 1 * (200025944856591439193129385080707248200000000 : Int) = (144776355160754267010026606831574519843460241 : Int) * 25003243107073929899141173135088406025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E0LogArgument / pow2z q11EdgeS000G010082E0LogK) = N3.frac (144776355160754267010026606831574519843460241) (200025944856591439193129385080707248200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200025944856591439193129385080707248200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795813193336 : Int)-1) * 200025944856591439193129385080707248200000000 < (144776355160754267010026606831574519843460241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102570424424319257551920295806151543247254015 rfl
  have hInt18 : (144776355160754267010026606831574519843460241 : Int) * 1099511627776 ≤ (795813193336 : Int) * 200025944856591439193129385080707248200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97455520432272181641209089274555704952745984 rfl
  have hBridge19 : (rup (q11EdgeS000G010082E0LogArgument / pow2z q11EdgeS000G010082E0LogK)) = N3.frac (795813193336) 1099511627776 := root129_rup_cert (795813193336 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G010082E0LogUp = N3.frac (99476649167) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795813193336 : Int) * 137438953472 = (99476649167 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G010082E0LogArgument / pow2z q11EdgeS000G010082E0LogK)) = q11EdgeS000G010082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G010082E0LogY_exact : logCoordinate q11EdgeS000G010082E0LogDown = q11EdgeS000G010082E0LogY := by
  have hBridge1 : q11EdgeS000G010082E0LogDown = N3.frac (795813193335) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795813193335 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303698434441 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G010082E0LogDown - (1 : Rat)) = N3.frac (-303698434441) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795813193335 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1895324821111 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G010082E0LogDown + (1 : Rat)) = N3.frac (1895324821111) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-303698434441 : Int) * 1099511627776 * (1895324821111 : Int) = (-303698434441 : Int) * 1099511627776 * (1895324821111 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G010082E0LogDown - (1 : Rat)) / (q11EdgeS000G010082E0LogDown + (1 : Rat))) = N3.frac (-303698434441) (1895324821111) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G010082E0LogDown = ((q11EdgeS000G010082E0LogDown - (1 : Rat)) / (q11EdgeS000G010082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G010082E0LogDown = N3.frac (-303698434441) (1895324821111) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt23 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-303698434441 : Int) * 1895324821111 = (-303698434441 : Int) * 1895324821111 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G010082E0LogDown = q11EdgeS000G010082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G010082E0LogH0 : Rat := ((2090733401124362766885144559828064755228175711186607207937416511553850984671399260400436295511246014167431348357763467511463468 : Rat) / 2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465)
def q11EdgeS000G010082E0LogH1 : Rat := ((195350208437921590719745386226870188389113968082194502288452961177246502093416880070493712930607033763 : Rat) / 576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665)
def q11EdgeS000G010082E0LogH2 : Rat := ((32725569179384568949303519158708385771086513136315661840814624687461107593568 : Rat) / 160622040898516532894626413292215760781836725948366458467092407993010941327865)
def q11EdgeS000G010082E0LogH3 : Rat := ((1303573992630437064499491386834221903638703205881679 : Rat) / 8942682980334139518160065821572030439524958449651413)
def q11EdgeS000G010082E0LogH4 : Rat := ((40344912604451115038859860 : Rat) / 355633361574424970976157779)
def q11EdgeS000G010082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082E0LogP1 : Rat := ((92232739081914374982481 : Rat) / 3592256177519444151274321)
def q11EdgeS000G010082E0LogP2 : Rat := ((8506878158552495342924564119688509129056915361 : Rat) / 12904304444926608251313226293754733678968194011041)
def q11EdgeS000G010082E0LogP3 : Rat := ((784612673599408528172623381386390199898437771811872348792266274790641 : Rat) / 46355567358879230272619455495588964150602229710928270841873710820493778161)
def q11EdgeS000G010082E0LogP4 : Rat := ((72366976004457494094548639806850683850987035227563403089815470247995776050260900496317760321 : Rat) / 166521073207352619087395272648355473656636153328239476921307293274717211940904492720611660029903681)
def q11EdgeS000G010082E0LogP5 : Rat := ((6674604415966286498193881808309321433435498977727639956518140892369279537511356291904298699219887641299523531936401 : Rat) / 598186353916280045275306126514446709157723887982831123576270332812482004836655752862812667650830168079832400379883038675601)
def q11EdgeS000G010082E0LogP6 : Rat := ((615617047572811984376326257029818759026831507041722228576851078363523014163456126629331392739184137311343249541089684360775474908381190881 : Rat) / 2148838625163589536415980790526405481161518715871528519403224223905274308000653715416631656236428538863736444295431216195405717846134620912280541921)
theorem q11EdgeS000G010082E0LogH6_exact : hsum (q11EdgeS000G010082E0LogY ^ 2) 6 0 = q11EdgeS000G010082E0LogH6 := by
  have hBridge1 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt2 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge6 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge8 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G010082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G010082E0LogH5_exact : hsum (q11EdgeS000G010082E0LogY ^ 2) 5 1 = q11EdgeS000G010082E0LogH5 := by
  have hBridge1 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt2 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge6 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge8 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92232739081914374982481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3592256177519444151274321 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH6)) = q11EdgeS000G010082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082E0LogY ^ 2) 5 0 q11EdgeS000G010082E0LogH6 q11EdgeS000G010082E0LogH5 q11EdgeS000G010082E0LogH6_exact hBridge32
theorem q11EdgeS000G010082E0LogH4_exact : hsum (q11EdgeS000G010082E0LogY ^ 2) 4 2 = q11EdgeS000G010082E0LogH4 := by
  have hBridge1 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt2 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge6 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge8 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E0LogH4 = N3.frac (40344912604451115038859860) (355633361574424970976157779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39514817952713885664017531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92232739081914374982481 : Int) * (1 : Int) * (39514817952713885664017531 : Int) = (92232739081914374982481 : Int) * 3592256177519444151274321 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH5) = N3.frac (92232739081914374982481) (39514817952713885664017531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39514817952713885664017531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355633361574424970976157779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39514817952713885664017531 + (92232739081914374982481 : Int) * 9) * (355633361574424970976157779 : Int) = (40344912604451115038859860 : Int) * 9 * 39514817952713885664017531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH5)) = N3.frac (40344912604451115038859860) (355633361574424970976157779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355633361574424970976157779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355633361574424970976157779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40344912604451115038859860 : Int) * 355633361574424970976157779 = (40344912604451115038859860 : Int) * 355633361574424970976157779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH5)) = q11EdgeS000G010082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082E0LogY ^ 2) 4 1 q11EdgeS000G010082E0LogH5 q11EdgeS000G010082E0LogH4 q11EdgeS000G010082E0LogH5_exact hBridge32
theorem q11EdgeS000G010082E0LogH3_exact : hsum (q11EdgeS000G010082E0LogY ^ 2) 3 3 = q11EdgeS000G010082E0LogH3 := by
  have hBridge1 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt2 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge6 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge8 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E0LogH3 = N3.frac (1303573992630437064499491386834221903638703205881679) (8942682980334139518160065821572030439524958449651413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082E0LogH4 = N3.frac (40344912604451115038859860) (355633361574424970976157779) := rfl
  have hInt19 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355633361574424970976157779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1277526140047734216880009403081718634217851207093059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92232739081914374982481 : Int) * (40344912604451115038859860 : Int) * (1277526140047734216880009403081718634217851207093059 : Int) = (3721121797528978231354569107500467060121714112660 : Int) * 3592256177519444151274321 * 355633361574424970976157779 := rfl
  have hBridge23 : ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH4) = N3.frac (3721121797528978231354569107500467060121714112660) (1277526140047734216880009403081718634217851207093059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1277526140047734216880009403081718634217851207093059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8942682980334139518160065821572030439524958449651413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1277526140047734216880009403081718634217851207093059 + (3721121797528978231354569107500467060121714112660 : Int) * 7) * (8942682980334139518160065821572030439524958449651413 : Int) = (1303573992630437064499491386834221903638703205881679 : Int) * 7 * 1277526140047734216880009403081718634217851207093059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH4)) = N3.frac (1303573992630437064499491386834221903638703205881679) (8942682980334139518160065821572030439524958449651413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8942682980334139518160065821572030439524958449651413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8942682980334139518160065821572030439524958449651413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1303573992630437064499491386834221903638703205881679 : Int) * 8942682980334139518160065821572030439524958449651413 = (1303573992630437064499491386834221903638703205881679 : Int) * 8942682980334139518160065821572030439524958449651413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH4)) = q11EdgeS000G010082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082E0LogY ^ 2) 3 2 q11EdgeS000G010082E0LogH4 q11EdgeS000G010082E0LogH3 q11EdgeS000G010082E0LogH4_exact hBridge32
theorem q11EdgeS000G010082E0LogH2_exact : hsum (q11EdgeS000G010082E0LogY ^ 2) 2 4 = q11EdgeS000G010082E0LogH2 := by
  have hBridge1 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt2 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge6 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge8 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E0LogH2 = N3.frac (32725569179384568949303519158708385771086513136315661840814624687461107593568) (160622040898516532894626413292215760781836725948366458467092407993010941327865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082E0LogH3 = N3.frac (1303573992630437064499491386834221903638703205881679) (8942682980334139518160065821572030439524958449651413) := rfl
  have hInt19 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8942682980334139518160065821572030439524958449651413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32124408179703306578925282658443152156367345189673291693418481598602188265573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92232739081914374982481 : Int) * (1303573992630437064499491386834221903638703205881679 : Int) * (32124408179703306578925282658443152156367345189673291693418481598602188265573 : Int) = (120232199936252474075647300053046722943833589328474029479228617771783865599 : Int) * 3592256177519444151274321 * 8942682980334139518160065821572030439524958449651413 := rfl
  have hBridge23 : ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH3) = N3.frac (120232199936252474075647300053046722943833589328474029479228617771783865599) (32124408179703306578925282658443152156367345189673291693418481598602188265573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32124408179703306578925282658443152156367345189673291693418481598602188265573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (160622040898516532894626413292215760781836725948366458467092407993010941327865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32124408179703306578925282658443152156367345189673291693418481598602188265573 + (120232199936252474075647300053046722943833589328474029479228617771783865599 : Int) * 5) * (160622040898516532894626413292215760781836725948366458467092407993010941327865 : Int) = (32725569179384568949303519158708385771086513136315661840814624687461107593568 : Int) * 5 * 32124408179703306578925282658443152156367345189673291693418481598602188265573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH3)) = N3.frac (32725569179384568949303519158708385771086513136315661840814624687461107593568) (160622040898516532894626413292215760781836725948366458467092407993010941327865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (160622040898516532894626413292215760781836725948366458467092407993010941327865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (160622040898516532894626413292215760781836725948366458467092407993010941327865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32725569179384568949303519158708385771086513136315661840814624687461107593568 : Int) * 160622040898516532894626413292215760781836725948366458467092407993010941327865 = (32725569179384568949303519158708385771086513136315661840814624687461107593568 : Int) * 160622040898516532894626413292215760781836725948366458467092407993010941327865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH3)) = q11EdgeS000G010082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082E0LogY ^ 2) 2 3 q11EdgeS000G010082E0LogH3 q11EdgeS000G010082E0LogH2 q11EdgeS000G010082E0LogH3_exact hBridge32
theorem q11EdgeS000G010082E0LogH1_exact : hsum (q11EdgeS000G010082E0LogY ^ 2) 1 5 = q11EdgeS000G010082E0LogH1 := by
  have hBridge1 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt2 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge6 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge8 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E0LogH1 = N3.frac (195350208437921590719745386226870188389113968082194502288452961177246502093416880070493712930607033763) (576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082E0LogH2 = N3.frac (32725569179384568949303519158708385771086513136315661840814624687461107593568) (160622040898516532894626413292215760781836725948366458467092407993010941327865) := rfl
  have hInt19 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (160622040898516532894626413292215760781836725948366458467092407993010941327865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92232739081914374982481 : Int) * (32725569179384568949303519158708385771086513136315661840814624687461107593568 : Int) * (576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665 : Int) = (3018368883429315673803846318019616315699210988077906444343037444948122301672190978187245596068282208 : Int) * 3592256177519444151274321 * 160622040898516532894626413292215760781836725948366458467092407993010941327865 := rfl
  have hBridge23 : ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH2) = N3.frac (3018368883429315673803846318019616315699210988077906444343037444948122301672190978187245596068282208) (576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665 + (3018368883429315673803846318019616315699210988077906444343037444948122301672190978187245596068282208 : Int) * 3) * (576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665 : Int) = (195350208437921590719745386226870188389113968082194502288452961177246502093416880070493712930607033763 : Int) * 3 * 576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH2)) = N3.frac (195350208437921590719745386226870188389113968082194502288452961177246502093416880070493712930607033763) (576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (195350208437921590719745386226870188389113968082194502288452961177246502093416880070493712930607033763 : Int) * 576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665 = (195350208437921590719745386226870188389113968082194502288452961177246502093416880070493712930607033763 : Int) * 576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH2)) = q11EdgeS000G010082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082E0LogY ^ 2) 1 4 q11EdgeS000G010082E0LogH2 q11EdgeS000G010082E0LogH1 q11EdgeS000G010082E0LogH2_exact hBridge32
theorem q11EdgeS000G010082E0LogH0_exact : hsum (q11EdgeS000G010082E0LogY ^ 2) 0 6 = q11EdgeS000G010082E0LogH0 := by
  have hBridge1 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt2 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge6 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge8 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G010082E0LogH0 = N3.frac (2090733401124362766885144559828064755228175711186607207937416511553850984671399260400436295511246014167431348357763467511463468) (2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G010082E0LogH1 = N3.frac (195350208437921590719745386226870188389113968082194502288452961177246502093416880070493712930607033763) (576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665) := rfl
  have hInt19 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92232739081914374982481 : Int) * (195350208437921590719745386226870188389113968082194502288452961177246502093416880070493712930607033763 : Int) * (2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465 : Int) = (18017684804452410006208831455506907996662439326097364745639808358600837912387076730790402101119481770812081041468738500506003 : Int) * 3592256177519444151274321 * 576995518663476825137824619726551716220244271282349787532329771196895139375234067276919402003616254665 := rfl
  have hBridge23 : ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH1) = N3.frac (18017684804452410006208831455506907996662439326097364745639808358600837912387076730790402101119481770812081041468738500506003) (2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465 + (18017684804452410006208831455506907996662439326097364745639808358600837912387076730790402101119481770812081041468738500506003 : Int) * 1) * (2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465 : Int) = (2090733401124362766885144559828064755228175711186607207937416511553850984671399260400436295511246014167431348357763467511463468 : Int) * 1 * 2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH1)) = N3.frac (2090733401124362766885144559828064755228175711186607207937416511553850984671399260400436295511246014167431348357763467511463468) (2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2090733401124362766885144559828064755228175711186607207937416511553850984671399260400436295511246014167431348357763467511463468 : Int) * 2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465 = (2090733401124362766885144559828064755228175711186607207937416511553850984671399260400436295511246014167431348357763467511463468 : Int) * 2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G010082E0LogY ^ 2) * q11EdgeS000G010082E0LogH1)) = q11EdgeS000G010082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G010082E0LogY ^ 2) 0 5 q11EdgeS000G010082E0LogH1 q11EdgeS000G010082E0LogH0 q11EdgeS000G010082E0LogH1_exact hBridge32
theorem q11EdgeS000G010082E0LogP0_exact : (q11EdgeS000G010082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G010082E0LogP0 := by
  have hBridge1 : q11EdgeS000G010082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G010082E0LogP1_exact : (q11EdgeS000G010082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G010082E0LogP1 := by
  have hBridge1 : q11EdgeS000G010082E0LogP1 = N3.frac (92232739081914374982481) (3592256177519444151274321) := rfl
  have hBridge2 : q11EdgeS000G010082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt4 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge8 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge10 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92232739081914374982481 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1 * 3592256177519444151274321 := rfl
  have hBridge15 : (q11EdgeS000G010082E0LogP0 * (q11EdgeS000G010082E0LogY ^ 2)) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92232739081914374982481 : Int) * 3592256177519444151274321 = (92232739081914374982481 : Int) * 3592256177519444151274321 := rfl
  have hBridge19 : (q11EdgeS000G010082E0LogP0 * (q11EdgeS000G010082E0LogY ^ 2)) = q11EdgeS000G010082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E0LogY ^ 2) 0 q11EdgeS000G010082E0LogP0 q11EdgeS000G010082E0LogP1 q11EdgeS000G010082E0LogP0_exact hBridge19
theorem q11EdgeS000G010082E0LogP2_exact : (q11EdgeS000G010082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G010082E0LogP2 := by
  have hBridge1 : q11EdgeS000G010082E0LogP2 = N3.frac (8506878158552495342924564119688509129056915361) (12904304444926608251313226293754733678968194011041) := rfl
  have hBridge2 : q11EdgeS000G010082E0LogP1 = N3.frac (92232739081914374982481) (3592256177519444151274321) := rfl
  have hBridge3 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt4 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge8 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge10 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge9.trans hBridge8
  have hInt11 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12904304444926608251313226293754733678968194011041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92232739081914374982481 : Int) * (92232739081914374982481 : Int) * (12904304444926608251313226293754733678968194011041 : Int) = (8506878158552495342924564119688509129056915361 : Int) * 3592256177519444151274321 * 3592256177519444151274321 := rfl
  have hBridge15 : (q11EdgeS000G010082E0LogP1 * (q11EdgeS000G010082E0LogY ^ 2)) = N3.frac (8506878158552495342924564119688509129056915361) (12904304444926608251313226293754733678968194011041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12904304444926608251313226293754733678968194011041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12904304444926608251313226293754733678968194011041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8506878158552495342924564119688509129056915361 : Int) * 12904304444926608251313226293754733678968194011041 = (8506878158552495342924564119688509129056915361 : Int) * 12904304444926608251313226293754733678968194011041 := rfl
  have hBridge19 : (q11EdgeS000G010082E0LogP1 * (q11EdgeS000G010082E0LogY ^ 2)) = q11EdgeS000G010082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E0LogY ^ 2) 1 q11EdgeS000G010082E0LogP1 q11EdgeS000G010082E0LogP2 q11EdgeS000G010082E0LogP1_exact hBridge19
theorem q11EdgeS000G010082E0LogP3_exact : (q11EdgeS000G010082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G010082E0LogP3 := by
  have hBridge1 : q11EdgeS000G010082E0LogP3 = N3.frac (784612673599408528172623381386390199898437771811872348792266274790641) (46355567358879230272619455495588964150602229710928270841873710820493778161) := rfl
  have hBridge2 : q11EdgeS000G010082E0LogP2 = N3.frac (8506878158552495342924564119688509129056915361) (12904304444926608251313226293754733678968194011041) := rfl
  have hBridge3 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt4 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge8 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge10 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge9.trans hBridge8
  have hInt11 : (12904304444926608251313226293754733678968194011041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46355567358879230272619455495588964150602229710928270841873710820493778161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8506878158552495342924564119688509129056915361 : Int) * (92232739081914374982481 : Int) * (46355567358879230272619455495588964150602229710928270841873710820493778161 : Int) = (784612673599408528172623381386390199898437771811872348792266274790641 : Int) * 12904304444926608251313226293754733678968194011041 * 3592256177519444151274321 := rfl
  have hBridge15 : (q11EdgeS000G010082E0LogP2 * (q11EdgeS000G010082E0LogY ^ 2)) = N3.frac (784612673599408528172623381386390199898437771811872348792266274790641) (46355567358879230272619455495588964150602229710928270841873710820493778161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46355567358879230272619455495588964150602229710928270841873710820493778161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46355567358879230272619455495588964150602229710928270841873710820493778161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (784612673599408528172623381386390199898437771811872348792266274790641 : Int) * 46355567358879230272619455495588964150602229710928270841873710820493778161 = (784612673599408528172623381386390199898437771811872348792266274790641 : Int) * 46355567358879230272619455495588964150602229710928270841873710820493778161 := rfl
  have hBridge19 : (q11EdgeS000G010082E0LogP2 * (q11EdgeS000G010082E0LogY ^ 2)) = q11EdgeS000G010082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E0LogY ^ 2) 2 q11EdgeS000G010082E0LogP2 q11EdgeS000G010082E0LogP3 q11EdgeS000G010082E0LogP2_exact hBridge19
theorem q11EdgeS000G010082E0LogP4_exact : (q11EdgeS000G010082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G010082E0LogP4 := by
  have hBridge1 : q11EdgeS000G010082E0LogP4 = N3.frac (72366976004457494094548639806850683850987035227563403089815470247995776050260900496317760321) (166521073207352619087395272648355473656636153328239476921307293274717211940904492720611660029903681) := rfl
  have hBridge2 : q11EdgeS000G010082E0LogP3 = N3.frac (784612673599408528172623381386390199898437771811872348792266274790641) (46355567358879230272619455495588964150602229710928270841873710820493778161) := rfl
  have hBridge3 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt4 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge8 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge10 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge9.trans hBridge8
  have hInt11 : (46355567358879230272619455495588964150602229710928270841873710820493778161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166521073207352619087395272648355473656636153328239476921307293274717211940904492720611660029903681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (784612673599408528172623381386390199898437771811872348792266274790641 : Int) * (92232739081914374982481 : Int) * (166521073207352619087395272648355473656636153328239476921307293274717211940904492720611660029903681 : Int) = (72366976004457494094548639806850683850987035227563403089815470247995776050260900496317760321 : Int) * 46355567358879230272619455495588964150602229710928270841873710820493778161 * 3592256177519444151274321 := rfl
  have hBridge15 : (q11EdgeS000G010082E0LogP3 * (q11EdgeS000G010082E0LogY ^ 2)) = N3.frac (72366976004457494094548639806850683850987035227563403089815470247995776050260900496317760321) (166521073207352619087395272648355473656636153328239476921307293274717211940904492720611660029903681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166521073207352619087395272648355473656636153328239476921307293274717211940904492720611660029903681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166521073207352619087395272648355473656636153328239476921307293274717211940904492720611660029903681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (72366976004457494094548639806850683850987035227563403089815470247995776050260900496317760321 : Int) * 166521073207352619087395272648355473656636153328239476921307293274717211940904492720611660029903681 = (72366976004457494094548639806850683850987035227563403089815470247995776050260900496317760321 : Int) * 166521073207352619087395272648355473656636153328239476921307293274717211940904492720611660029903681 := rfl
  have hBridge19 : (q11EdgeS000G010082E0LogP3 * (q11EdgeS000G010082E0LogY ^ 2)) = q11EdgeS000G010082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E0LogY ^ 2) 3 q11EdgeS000G010082E0LogP3 q11EdgeS000G010082E0LogP4 q11EdgeS000G010082E0LogP3_exact hBridge19
theorem q11EdgeS000G010082E0LogP5_exact : (q11EdgeS000G010082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G010082E0LogP5 := by
  have hBridge1 : q11EdgeS000G010082E0LogP5 = N3.frac (6674604415966286498193881808309321433435498977727639956518140892369279537511356291904298699219887641299523531936401) (598186353916280045275306126514446709157723887982831123576270332812482004836655752862812667650830168079832400379883038675601) := rfl
  have hBridge2 : q11EdgeS000G010082E0LogP4 = N3.frac (72366976004457494094548639806850683850987035227563403089815470247995776050260900496317760321) (166521073207352619087395272648355473656636153328239476921307293274717211940904492720611660029903681) := rfl
  have hBridge3 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt4 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge8 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge10 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge9.trans hBridge8
  have hInt11 : (166521073207352619087395272648355473656636153328239476921307293274717211940904492720611660029903681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598186353916280045275306126514446709157723887982831123576270332812482004836655752862812667650830168079832400379883038675601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (72366976004457494094548639806850683850987035227563403089815470247995776050260900496317760321 : Int) * (92232739081914374982481 : Int) * (598186353916280045275306126514446709157723887982831123576270332812482004836655752862812667650830168079832400379883038675601 : Int) = (6674604415966286498193881808309321433435498977727639956518140892369279537511356291904298699219887641299523531936401 : Int) * 166521073207352619087395272648355473656636153328239476921307293274717211940904492720611660029903681 * 3592256177519444151274321 := rfl
  have hBridge15 : (q11EdgeS000G010082E0LogP4 * (q11EdgeS000G010082E0LogY ^ 2)) = N3.frac (6674604415966286498193881808309321433435498977727639956518140892369279537511356291904298699219887641299523531936401) (598186353916280045275306126514446709157723887982831123576270332812482004836655752862812667650830168079832400379883038675601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598186353916280045275306126514446709157723887982831123576270332812482004836655752862812667650830168079832400379883038675601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598186353916280045275306126514446709157723887982831123576270332812482004836655752862812667650830168079832400379883038675601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6674604415966286498193881808309321433435498977727639956518140892369279537511356291904298699219887641299523531936401 : Int) * 598186353916280045275306126514446709157723887982831123576270332812482004836655752862812667650830168079832400379883038675601 = (6674604415966286498193881808309321433435498977727639956518140892369279537511356291904298699219887641299523531936401 : Int) * 598186353916280045275306126514446709157723887982831123576270332812482004836655752862812667650830168079832400379883038675601 := rfl
  have hBridge19 : (q11EdgeS000G010082E0LogP4 * (q11EdgeS000G010082E0LogY ^ 2)) = q11EdgeS000G010082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E0LogY ^ 2) 4 q11EdgeS000G010082E0LogP4 q11EdgeS000G010082E0LogP5 q11EdgeS000G010082E0LogP4_exact hBridge19
theorem q11EdgeS000G010082E0LogP6_exact : (q11EdgeS000G010082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G010082E0LogP6 := by
  have hBridge1 : q11EdgeS000G010082E0LogP6 = N3.frac (615617047572811984376326257029818759026831507041722228576851078363523014163456126629331392739184137311343249541089684360775474908381190881) (2148838625163589536415980790526405481161518715871528519403224223905274308000653715416631656236428538863736444295431216195405717846134620912280541921) := rfl
  have hBridge2 : q11EdgeS000G010082E0LogP5 = N3.frac (6674604415966286498193881808309321433435498977727639956518140892369279537511356291904298699219887641299523531936401) (598186353916280045275306126514446709157723887982831123576270332812482004836655752862812667650830168079832400379883038675601) := rfl
  have hBridge3 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hInt4 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge8 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge10 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge9.trans hBridge8
  have hInt11 : (598186353916280045275306126514446709157723887982831123576270332812482004836655752862812667650830168079832400379883038675601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2148838625163589536415980790526405481161518715871528519403224223905274308000653715416631656236428538863736444295431216195405717846134620912280541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6674604415966286498193881808309321433435498977727639956518140892369279537511356291904298699219887641299523531936401 : Int) * (92232739081914374982481 : Int) * (2148838625163589536415980790526405481161518715871528519403224223905274308000653715416631656236428538863736444295431216195405717846134620912280541921 : Int) = (615617047572811984376326257029818759026831507041722228576851078363523014163456126629331392739184137311343249541089684360775474908381190881 : Int) * 598186353916280045275306126514446709157723887982831123576270332812482004836655752862812667650830168079832400379883038675601 * 3592256177519444151274321 := rfl
  have hBridge15 : (q11EdgeS000G010082E0LogP5 * (q11EdgeS000G010082E0LogY ^ 2)) = N3.frac (615617047572811984376326257029818759026831507041722228576851078363523014163456126629331392739184137311343249541089684360775474908381190881) (2148838625163589536415980790526405481161518715871528519403224223905274308000653715416631656236428538863736444295431216195405717846134620912280541921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2148838625163589536415980790526405481161518715871528519403224223905274308000653715416631656236428538863736444295431216195405717846134620912280541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2148838625163589536415980790526405481161518715871528519403224223905274308000653715416631656236428538863736444295431216195405717846134620912280541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (615617047572811984376326257029818759026831507041722228576851078363523014163456126629331392739184137311343249541089684360775474908381190881 : Int) * 2148838625163589536415980790526405481161518715871528519403224223905274308000653715416631656236428538863736444295431216195405717846134620912280541921 = (615617047572811984376326257029818759026831507041722228576851078363523014163456126629331392739184137311343249541089684360775474908381190881 : Int) * 2148838625163589536415980790526405481161518715871528519403224223905274308000653715416631656236428538863736444295431216195405717846134620912280541921 := rfl
  have hBridge19 : (q11EdgeS000G010082E0LogP5 * (q11EdgeS000G010082E0LogY ^ 2)) = q11EdgeS000G010082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E0LogY ^ 2) 5 q11EdgeS000G010082E0LogP5 q11EdgeS000G010082E0LogP6 q11EdgeS000G010082E0LogP5_exact hBridge19
def q11EdgeS000G010082E0LogPositive : QI := ⟨((1930945424179 : Rat) / 1099511627776), ((482736356097 : Rat) / 274877906944)⟩
theorem q11EdgeS000G010082E0LogPositive_exact : logPos q11EdgeS000G010082E0LogArgument q11EdgeS000G010082E0LogK = q11EdgeS000G010082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G010082E0LogArgument q11EdgeS000G010082E0LogK q11EdgeS000G010082E0LogDown q11EdgeS000G010082E0LogUp q11EdgeS000G010082E0LogY q11EdgeS000G010082E0LogH0 q11EdgeS000G010082E0LogP6 q11EdgeS000G010082E0LogPositive
    q11EdgeS000G010082E0LogDown_exact q11EdgeS000G010082E0LogUp_exact q11EdgeS000G010082E0LogY_exact q11EdgeS000G010082E0LogH0_exact q11EdgeS000G010082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E0LogDown = N3.frac (795813193335) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082E0LogUp = N3.frac (99476649167) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G010082E0LogY = N3.frac (-303698434441) (1895324821111) := rfl
  have hBridge7 : q11EdgeS000G010082E0LogH0 = N3.frac (2090733401124362766885144559828064755228175711186607207937416511553850984671399260400436295511246014167431348357763467511463468) (2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465) := rfl
  have hBridge8 : q11EdgeS000G010082E0LogP6 = N3.frac (615617047572811984376326257029818759026831507041722228576851078363523014163456126629331392739184137311343249541089684360775474908381190881) (2148838625163589536415980790526405481161518715871528519403224223905274308000653715416631656236428538863736444295431216195405717846134620912280541921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795813193335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795813193334 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G010082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1895324821111 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1895324821110 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-303698434441 : Int) * 1 < (0 : Int) * 1895324821111 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303698434440 rfl
  have hBridge16 : q11EdgeS000G010082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G010082E0LogY) = N3.frac (303698434441) (1895324821111) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-303698434441) (1895324821111))
  have hInt18 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-303698434441 : Int) * (2090733401124362766885144559828064755228175711186607207937416511553850984671399260400436295511246014167431348357763467511463468 : Int) * (3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615 : Int) = (-634952460754976241446769440879751326297566833219834379456999543265048132309310244212457789700119050211850206546598461451415021452364501388 : Int) * 1895324821111 * 2072715716319910356878935728372557847231513271860509843191776703195250146759012183669645893410126532396619267316294729010957465 := rfl
  have hBridge22 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogH0) = N3.frac (-634952460754976241446769440879751326297566833219834379456999543265048132309310244212457789700119050211850206546598461451415021452364501388) (3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-634952460754976241446769440879751326297566833219834379456999543265048132309310244212457789700119050211850206546598461451415021452364501388 : Int) * (3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615 : Int) = (-1269904921509952482893538881759502652595133666439668758913999086530096264618620488424915579400238100423700413093196922902830042904729002776 : Int) * 1 * 3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogH0)) = N3.frac (-1269904921509952482893538881759502652595133666439668758913999086530096264618620488424915579400238100423700413093196922902830042904729002776) (3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2148838625163589536415980790526405481161518715871528519403224223905274308000653715416631656236428538863736444295431216195405717846134620912280541921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4072747182834587521218250211886071832104305340656283227496050644649885837620723319243084896690488567943446387489289386270162508196791640603391917739465461294231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303698434441 : Int) * (615617047572811984376326257029818759026831507041722228576851078363523014163456126629331392739184137311343249541089684360775474908381190881 : Int) * (4072747182834587521218250211886071832104305340656283227496050644649885837620723319243084896690488567943446387489289386270162508196791640603391917739465461294231 : Int) = (186961933563053618611132836042997327770422165401263708087179223952604547682715094931117794285464337137076119876402528841542353558383645580210885532521 : Int) * 1895324821111 * 2148838625163589536415980790526405481161518715871528519403224223905274308000653715416631656236428538863736444295431216195405717846134620912280541921 := rfl
  have hBridge32 : ((-q11EdgeS000G010082E0LogY) * q11EdgeS000G010082E0LogP6) = N3.frac (186961933563053618611132836042997327770422165401263708087179223952604547682715094931117794285464337137076119876402528841542353558383645580210885532521) (4072747182834587521218250211886071832104305340656283227496050644649885837620723319243084896690488567943446387489289386270162508196791640603391917739465461294231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1895324821111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-303698434441 : Int) * (-303698434441 : Int) * (3592256177519444151274321 : Int) = (92232739081914374982481 : Int) * 1895324821111 * 1895324821111 := rfl
  have hBridge37 : (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) = N3.frac (92232739081914374982481) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G010082E0LogY ^ 2) = (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogY) := pow_two q11EdgeS000G010082E0LogY
  have hBridge39 : (q11EdgeS000G010082E0LogY ^ 2) = N3.frac (92232739081914374982481) (3592256177519444151274321) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3592256177519444151274321 - (92232739081914374982481 : Int) * 1) * (3592256177519444151274321 : Int) = (3500023438437529776291840 : Int) * 1 * 3592256177519444151274321 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G010082E0LogY ^ 2)) = N3.frac (3500023438437529776291840) (3592256177519444151274321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4072747182834587521218250211886071832104305340656283227496050644649885837620723319243084896690488567943446387489289386270162508196791640603391917739465461294231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3592256177519444151274321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3968177628298982281877366185193630081103365118853438244399610514688402550159391233401093409170023612829646041167841144527882577171532312731207797489973581578240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3500023438437529776291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (186961933563053618611132836042997327770422165401263708087179223952604547682715094931117794285464337137076119876402528841542353558383645580210885532521 : Int) * 3592256177519444151274321 * (3968177628298982281877366185193630081103365118853438244399610514688402550159391233401093409170023612829646041167841144527882577171532312731207797489973581578240 : Int) = (186961933563053618611132836042997327770422165401263708087179223952604547682715094931117794285464337137076119876402528841542353558383645580210885532521 : Int) * 4072747182834587521218250211886071832104305340656283227496050644649885837620723319243084896690488567943446387489289386270162508196791640603391917739465461294231 * (3500023438437529776291840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G010082E0LogY) * q11EdgeS000G010082E0LogP6) / ((1 : Rat) - (q11EdgeS000G010082E0LogY ^ 2))) = N3.frac (186961933563053618611132836042997327770422165401263708087179223952604547682715094931117794285464337137076119876402528841542353558383645580210885532521) (3968177628298982281877366185193630081103365118853438244399610514688402550159391233401093409170023612829646041167841144527882577171532312731207797489973581578240) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3968177628298982281877366185193630081103365118853438244399610514688402550159391233401093409170023612829646041167841144527882577171532312731207797489973581578240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1984088814149491140938683092596815040551682559426719122199805257344201275079695616700546704585011806414823020583920572263941288585766156365603898744986790789120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (186961933563053618611132836042997327770422165401263708087179223952604547682715094931117794285464337137076119876402528841542353558383645580210885532521 : Int) * (1984088814149491140938683092596815040551682559426719122199805257344201275079695616700546704585011806414823020583920572263941288585766156365603898744986790789120 : Int) = (186961933563053618611132836042997327770422165401263708087179223952604547682715094931117794285464337137076119876402528841542353558383645580210885532521 : Int) * 1 * 3968177628298982281877366185193630081103365118853438244399610514688402550159391233401093409170023612829646041167841144527882577171532312731207797489973581578240 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G010082E0LogY) * q11EdgeS000G010082E0LogP6) / ((1 : Rat) - (q11EdgeS000G010082E0LogY ^ 2)))) = N3.frac (186961933563053618611132836042997327770422165401263708087179223952604547682715094931117794285464337137076119876402528841542353558383645580210885532521) (1984088814149491140938683092596815040551682559426719122199805257344201275079695616700546704585011806414823020583920572263941288585766156365603898744986790789120) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G010082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G010082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G010082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G010082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((99476649167 : Int) * 1099511627776 - (795813193335 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G010082E0LogUp - q11EdgeS000G010082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795813193335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795813193335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795813193335 : Int) = (1 : Int) * 1099511627776 * (795813193335 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G010082E0LogUp - q11EdgeS000G010082E0LogDown) / q11EdgeS000G010082E0LogDown) = N3.frac (1) (795813193335) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1984088814149491140938683092596815040551682559426719122199805257344201275079695616700546704585011806414823020583920572263941288585766156365603898744986790789120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (458324516068532453556835794389864274367438671227572117228155014446510494543409687457826288759137727281824117754885652192970437663311982120454500610091948672286720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1269904921509952482893538881759502652595133666439668758913999086530096264618620488424915579400238100423700413093196922902830042904729002776 : Int) * 1984088814149491140938683092596815040551682559426719122199805257344201275079695616700546704585011806414823020583920572263941288585766156365603898744986790789120 - (186961933563053618611132836042997327770422165401263708087179223952604547682715094931117794285464337137076119876402528841542353558383645580210885532521 : Int) * 3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615) * (458324516068532453556835794389864274367438671227572117228155014446510494543409687457826288759137727281824117754885652192970437663311982120454500610091948672286720 : Int) = (-148156566372255048540193262193407964949176230248159606042896550834189066491605016182846429351356391942588026199787381777076010564255623644403470580182140236217279 : Int) * 3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615 * 1984088814149491140938683092596815040551682559426719122199805257344201275079695616700546704585011806414823020583920572263941288585766156365603898744986790789120 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082E0LogY) * q11EdgeS000G010082E0LogP6) / ((1 : Rat) - (q11EdgeS000G010082E0LogY ^ 2))))) = N3.frac (-148156566372255048540193262193407964949176230248159606042896550834189066491605016182846429351356391942588026199787381777076010564255623644403470580182140236217279) (458324516068532453556835794389864274367438671227572117228155014446510494543409687457826288759137727281824117754885652192970437663311982120454500610091948672286720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G010082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (458324516068532453556835794389864274367438671227572117228155014446510494543409687457826288759137727281824117754885652192970437663311982120454500610091948672286720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (43709231955388303142245845259653499066108576891667567942443372196818398908940285440237645030893109062368785644043507785126727835017393314404916821488566272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-148156566372255048540193262193407964949176230248159606042896550834189066491605016182846429351356391942588026199787381777076010564255623644403470580182140236217279 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 458324516068532453556835794389864274367438671227572117228155014446510494543409687457826288759137727281824117754885652192970437663311982120454500610091948672286720) * (43709231955388303142245845259653499066108576891667567942443372196818398908940285440237645030893109062368785644043507785126727835017393314404916821488566272000000000000000000000 : Int) = (76761481467338448630732099425481850184222564470556786918445707032603085685041302942706702837346369642338258962668503310420635523486697662902671485969810712704470422241307190897 : Int) * 458324516068532453556835794389864274367438671227572117228155014446510494543409687457826288759137727281824117754885652192970437663311982120454500610091948672286720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082E0LogY) * q11EdgeS000G010082E0LogP6) / ((1 : Rat) - (q11EdgeS000G010082E0LogY ^ 2))))) + ((q11EdgeS000G010082E0LogK : Rat) * L2.lo)) = N3.frac (76761481467338448630732099425481850184222564470556786918445707032603085685041302942706702837346369642338258962668503310420635523486697662902671485969810712704470422241307190897) (43709231955388303142245845259653499066108576891667567942443372196818398908940285440237645030893109062368785644043507785126727835017393314404916821488566272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1984088814149491140938683092596815040551682559426719122199805257344201275079695616700546704585011806414823020583920572263941288585766156365603898744986790789120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (458324516068532453556835794389864274367438671227572117228155014446510494543409687457826288759137727281824117754885652192970437663311982120454500610091948672286720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1269904921509952482893538881759502652595133666439668758913999086530096264618620488424915579400238100423700413093196922902830042904729002776 : Int) * 1984088814149491140938683092596815040551682559426719122199805257344201275079695616700546704585011806414823020583920572263941288585766156365603898744986790789120 + (186961933563053618611132836042997327770422165401263708087179223952604547682715094931117794285464337137076119876402528841542353558383645580210885532521 : Int) * 3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615) * (458324516068532453556835794389864274367438671227572117228155014446510494543409687457826288759137727281824117754885652192970437663311982120454500610091948672286720 : Int) = (-148156566285878635234062490395064594697311464818224565627512717697912265025501715153432055493179970982703502442458214394178042239463056300430226322124711120192577 : Int) * 3928469544247992320399125027661784688965567158590843128692708841249794826510921263440741078448263843770497158927432196318045179309955043615 * 1984088814149491140938683092596815040551682559426719122199805257344201275079695616700546704585011806414823020583920572263941288585766156365603898744986790789120 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082E0LogY) * q11EdgeS000G010082E0LogP6) / ((1 : Rat) - (q11EdgeS000G010082E0LogY ^ 2))))) = N3.frac (-148156566285878635234062490395064594697311464818224565627512717697912265025501715153432055493179970982703502442458214394178042239463056300430226322124711120192577) (458324516068532453556835794389864274367438671227572117228155014446510494543409687457826288759137727281824117754885652192970437663311982120454500610091948672286720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (458324516068532453556835794389864274367438671227572117228155014446510494543409687457826288759137727281824117754885652192970437663311982120454500610091948672286720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795813193335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (91664903213706490711367158877972854873487734245514423445631002889302098908681937491565257751827545456364823550977130438594087532662396424090900122018389734457344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-148156566285878635234062490395064594697311464818224565627512717697912265025501715153432055493179970982703502442458214394178042239463056300430226322124711120192577 : Int) * 795813193335 + (1 : Int) * 458324516068532453556835794389864274367438671227572117228155014446510494543409687457826288759137727281824117754885652192970437663311982120454500610091948672286720) * (91664903213706490711367158877972854873487734245514423445631002889302098908681937491565257751827545456364823550977130438594087532662396424090900122018389734457344 : Int) = (-29631313257060543101658776721838999225084411632696812735845016471027861406461799332448463190449138203429223147396570188473552865374383936115234638653035298026509 : Int) * 458324516068532453556835794389864274367438671227572117228155014446510494543409687457826288759137727281824117754885652192970437663311982120454500610091948672286720 * 795813193335 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082E0LogY) * q11EdgeS000G010082E0LogP6) / ((1 : Rat) - (q11EdgeS000G010082E0LogY ^ 2))))) + ((q11EdgeS000G010082E0LogUp - q11EdgeS000G010082E0LogDown) / q11EdgeS000G010082E0LogDown)) = N3.frac (-29631313257060543101658776721838999225084411632696812735845016471027861406461799332448463190449138203429223147396570188473552865374383936115234638653035298026509) (91664903213706490711367158877972854873487734245514423445631002889302098908681937491565257751827545456364823550977130438594087532662396424090900122018389734457344) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G010082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (91664903213706490711367158877972854873487734245514423445631002889302098908681937491565257751827545456364823550977130438594087532662396424090900122018389734457344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (43709231955388303142245845259653499066108576891667567942443372196818398908940285440237645030893109062368785644043507785126727835017393314404916821488566272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-29631313257060543101658776721838999225084411632696812735845016471027861406461799332448463190449138203429223147396570188473552865374383936115234638653035298026509 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 91664903213706490711367158877972854873487734245514423445631002889302098908681937491565257751827545456364823550977130438594087532662396424090900122018389734457344) * (43709231955388303142245845259653499066108576891667567942443372196818398908940285440237645030893109062368785644043507785126727835017393314404916821488566272000000000000000000000 : Int) = (76761481475630869307275750255981362492765262326300684851144317766849575764060895663114536402366065876832982218692095688708305524578498440376713300765009123925602462439659608463 : Int) * 91664903213706490711367158877972854873487734245514423445631002889302098908681937491565257751827545456364823550977130438594087532662396424090900122018389734457344 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082E0LogY) * q11EdgeS000G010082E0LogP6) / ((1 : Rat) - (q11EdgeS000G010082E0LogY ^ 2))))) + ((q11EdgeS000G010082E0LogUp - q11EdgeS000G010082E0LogDown) / q11EdgeS000G010082E0LogDown)) + ((q11EdgeS000G010082E0LogK : Rat) * L2.hi)) = N3.frac (76761481475630869307275750255981362492765262326300684851144317766849575764060895663114536402366065876832982218692095688708305524578498440376713300765009123925602462439659608463) (43709231955388303142245845259653499066108576891667567942443372196818398908940285440237645030893109062368785644043507785126727835017393314404916821488566272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (43709231955388303142245845259653499066108576891667567942443372196818398908940285440237645030893109062368785644043507785126727835017393314404916821488566272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930945424179 : Int) * 43709231955388303142245845259653499066108576891667567942443372196818398908940285440237645030893109062368785644043507785126727835017393314404916821488566272000000000000000000000 ≤ (76761481467338448630732099425481850184222564470556786918445707032603085685041302942706702837346369642338258962668503310420635523486697662902671485969810712704470422241307190897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14986016627866728283401360430110965139927098466002715023951088624836787546368465294698612127726276878750446643619321031321963094410431765195300434702266502585703729214439555072 rfl
  have hInt115 : (76761481467338448630732099425481850184222564470556786918445707032603085685041302942706702837346369642338258962668503310420635523486697662902671485969810712704470422241307190897 : Int) * 1099511627776 < ((1930945424179 : Int)+1) * 43709231955388303142245845259653499066108576891667567942443372196818398908940285440237645030893109062368785644043507785126727835017393314404916821488566272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28723215327521574858844484829542533926181478425664852918492283571981611362571820145539032903166832183618339000424186753804764740606961549209616386786299769414296270785560444927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082E0LogY) * q11EdgeS000G010082E0LogP6) / ((1 : Rat) - (q11EdgeS000G010082E0LogY ^ 2))))) + ((q11EdgeS000G010082E0LogK : Rat) * L2.lo))) = N3.frac (1930945424179) 1099511627776 := root129_rdn_cert (1930945424179 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (43709231955388303142245845259653499066108576891667567942443372196818398908940285440237645030893109062368785644043507785126727835017393314404916821488566272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930945424388 : Int)-1) * 43709231955388303142245845259653499066108576891667567942443372196818398908940285440237645030893109062368785644043507785126727835017393314404916821488566272000000000000000000000 < (76761481475630869307275750255981362492765262326300684851144317766849575764060895663114536402366065876832982218692095688708305524578498440376713300765009123925602462439659608463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41078726176968380856558591962112429156861152359799367820874527284077072698966231381763785992310560019185885592752904215732143458378691740330326755716395334504036280511955468287 rfl
  have hInt119 : (76761481475630869307275750255981362492765262326300684851144317766849575764060895663114536402366065876832982218692095688708305524578498440376713300765009123925602462439659608463 : Int) * 1099511627776 ≤ (1930945424388 : Int) * 43709231955388303142245845259653499066108576891667567942443372196818398908940285440237645030893109062368785644043507785126727835017393314404916821488566272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2630505778419922285687253297541069909247424531868200121568844912741326209974054058473859038582549043182900051290603569394584376638701574074590065772170937495963719488044531712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082E0LogY) * q11EdgeS000G010082E0LogP6) / ((1 : Rat) - (q11EdgeS000G010082E0LogY ^ 2))))) + ((q11EdgeS000G010082E0LogUp - q11EdgeS000G010082E0LogDown) / q11EdgeS000G010082E0LogDown)) + ((q11EdgeS000G010082E0LogK : Rat) * L2.hi))) = N3.frac (1930945424388) 1099511627776 := root129_rup_cert (1930945424388 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G010082E0LogPositive.lo = N3.frac (1930945424179) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G010082E0LogPositive.hi = N3.frac (482736356097) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930945424179 : Int) * 1099511627776 = (1930945424179 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G010082E0LogY) * q11EdgeS000G010082E0LogP6) / ((1 : Rat) - (q11EdgeS000G010082E0LogY ^ 2))))) + ((q11EdgeS000G010082E0LogK : Rat) * L2.lo))) = q11EdgeS000G010082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930945424388 : Int) * 274877906944 = (482736356097 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G010082E0LogY * q11EdgeS000G010082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G010082E0LogY) * q11EdgeS000G010082E0LogP6) / ((1 : Rat) - (q11EdgeS000G010082E0LogY ^ 2))))) + ((q11EdgeS000G010082E0LogUp - q11EdgeS000G010082E0LogDown) / q11EdgeS000G010082E0LogDown)) + ((q11EdgeS000G010082E0LogK : Rat) * L2.hi))) = q11EdgeS000G010082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G010082E0LogValue : QI := ⟨((1930945424179 : Rat) / 1099511627776), ((482736356097 : Rat) / 274877906944)⟩
theorem q11EdgeS000G010082E0LogValue_exact : logI q11EdgeS000G010082E0LogArgument = q11EdgeS000G010082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G010082E0LogArgument q11EdgeS000G010082E0LogK q11EdgeS000G010082E0LogPositive q11EdgeS000G010082E0LogValue q11EdgeS000G010082E0LogK_exact q11EdgeS000G010082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E0LogArgument = N3.frac (144776355160754267010026606831574519843460241) (25003243107073929899141173135088406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25003243107073929899141173135088406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25003243107073929899141173135088406024999999 rfl
  have hInt7 : (0 : Int) * 25003243107073929899141173135088406025000000 < (144776355160754267010026606831574519843460241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144776355160754267010026606831574519843460240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G010082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082E0LogPositive.lo = N3.frac (1930945424179) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G010082E0LogPositive.hi = N3.frac (482736356097) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G010082E0LogValue.lo = N3.frac (1930945424179) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G010082E0LogValue.hi = N3.frac (482736356097) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930945424179 : Int) * 1099511627776 = (1930945424179 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G010082E0LogPositive.lo = q11EdgeS000G010082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (482736356097 : Int) * 274877906944 = (482736356097 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G010082E0LogPositive.hi = q11EdgeS000G010082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G010082E0AtanMagnitude : Rat := ((12031951290111412186921 : Rat) / 92213410850000000000)
def q11EdgeS000G010082E0AtanReduced : Rat := ((92213410850000000000 : Rat) / 12031951290111412186921)
def q11EdgeS000G010082E0AtanRatio : Rat := ((92213410850000000000 : Rat) / 12031951290111412186921)
def q11EdgeS000G010082E0AtanDown : Rat := ((8426706111 : Rat) / 1099511627776)
def q11EdgeS000G010082E0AtanUp : Rat := ((131667283 : Rat) / 17179869184)
def q11EdgeS000G010082E0AtanIndex : Nat := 0
theorem q11EdgeS000G010082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G010082E0AtanArgument = q11EdgeS000G010082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G010082E0AtanArgument = N3.frac (12031951290111412186921) (92213410850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (0 : Int) * 92213410850000000000 ≤ (12031951290111412186921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031951290111412186921 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G010082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G010082E0AtanMagnitude = N3.frac (12031951290111412186921) (92213410850000000000) := rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031951290111412186921 : Int) * 92213410850000000000 = (12031951290111412186921 : Int) * 92213410850000000000 := rfl
  have hBridge11 : q11EdgeS000G010082E0AtanArgument = q11EdgeS000G010082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G010082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G010082E0AtanMagnitude = q11EdgeS000G010082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G010082E0AtanMagnitude = N3.frac (12031951290111412186921) (92213410850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt5 : (1 : Int) * 92213410850000000000 < (12031951290111412186921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11939737879261412186920 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G010082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (92213410850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031951290111412186921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031951290111412186921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 92213410850000000000 * (12031951290111412186921 : Int) = (92213410850000000000 : Int) * 1 * (12031951290111412186921 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G010082E0AtanMagnitude) = N3.frac (92213410850000000000) (12031951290111412186921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G010082E0AtanReduced = N3.frac (92213410850000000000) (12031951290111412186921) := rfl
  have hInt14 : (12031951290111412186921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031951290111412186921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (92213410850000000000 : Int) * 12031951290111412186921 = (92213410850000000000 : Int) * 12031951290111412186921 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G010082E0AtanMagnitude) = q11EdgeS000G010082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G010082E0AtanIndex_exact : atIdx q11EdgeS000G010082E0AtanReduced = q11EdgeS000G010082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G010082E0AtanReduced = N3.frac (92213410850000000000) (12031951290111412186921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031951290111412186921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031951290111412186920 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (92213410850000000000 : Int) * 8 < (1 : Int) * 12031951290111412186921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11294244003311412186920 rfl
  have hBridge13 : q11EdgeS000G010082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G010082E0AtanIndex]
theorem q11EdgeS000G010082E0AtanRatio_exact : (q11EdgeS000G010082E0AtanReduced - (q11EdgeS000G010082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G010082E0AtanReduced * ((q11EdgeS000G010082E0AtanIndex : Rat) / 4)) = q11EdgeS000G010082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G010082E0AtanReduced = N3.frac (92213410850000000000) (12031951290111412186921) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G010082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G010082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G010082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G010082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031951290111412186921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031951290111412186921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((92213410850000000000 : Int) * 1 - (0 : Int) * 12031951290111412186921) * (12031951290111412186921 : Int) = (92213410850000000000 : Int) * 12031951290111412186921 * 1 := rfl
  have hBridge16 : (q11EdgeS000G010082E0AtanReduced - ((q11EdgeS000G010082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (92213410850000000000) (12031951290111412186921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031951290111412186921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92213410850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031951290111412186921 * 1 := rfl
  have hBridge22 : (q11EdgeS000G010082E0AtanReduced * ((q11EdgeS000G010082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G010082E0AtanReduced * ((q11EdgeS000G010082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031951290111412186921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031951290111412186921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (92213410850000000000 : Int) * 1 * (12031951290111412186921 : Int) = (92213410850000000000 : Int) * 12031951290111412186921 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082E0AtanReduced - ((q11EdgeS000G010082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082E0AtanReduced * ((q11EdgeS000G010082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (92213410850000000000) (12031951290111412186921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G010082E0AtanRatio = N3.frac (92213410850000000000) (12031951290111412186921) := rfl
  have hInt35 : (12031951290111412186921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031951290111412186921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (92213410850000000000 : Int) * 12031951290111412186921 = (92213410850000000000 : Int) * 12031951290111412186921 := rfl
  have hBridge38 : ((q11EdgeS000G010082E0AtanReduced - ((q11EdgeS000G010082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G010082E0AtanReduced * ((q11EdgeS000G010082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G010082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G010082E0AtanDown_exact : rdn q11EdgeS000G010082E0AtanRatio = q11EdgeS000G010082E0AtanDown := by
  have hBridge1 : q11EdgeS000G010082E0AtanRatio = N3.frac (92213410850000000000) (12031951290111412186921) := rfl
  have hInt2 : 0 < (12031951290111412186921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8426706111 : Int) * 12031951290111412186921 ≤ (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2824388823232935025769 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 < ((8426706111 : Int)+1) * 12031951290111412186921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9207562466878477161151 rfl
  have hBridge5 : (rdn q11EdgeS000G010082E0AtanRatio) = N3.frac (8426706111) 1099511627776 := root129_rdn_cert (8426706111 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8426706111 : Int) * 1099511627776 = (8426706111 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G010082E0AtanRatio) = q11EdgeS000G010082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G010082E0AtanUp_exact : rup q11EdgeS000G010082E0AtanRatio = q11EdgeS000G010082E0AtanUp := by
  have hBridge1 : q11EdgeS000G010082E0AtanRatio = N3.frac (92213410850000000000) (12031951290111412186921) := rfl
  have hInt2 : 0 < (12031951290111412186921 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8426706112 : Int)-1) * 12031951290111412186921 < (92213410850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2824388823232935025768 rfl
  have hInt4 : (92213410850000000000 : Int) * 1099511627776 ≤ (8426706112 : Int) * 12031951290111412186921 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9207562466878477161152 rfl
  have hBridge5 : (rup q11EdgeS000G010082E0AtanRatio) = N3.frac (8426706112) 1099511627776 := root129_rup_cert (8426706112 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G010082E0AtanUp = N3.frac (131667283) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8426706112 : Int) * 17179869184 = (131667283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G010082E0AtanRatio) = q11EdgeS000G010082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G010082E0AtanH0 : Rat := ((994146738777449646394263351754729650501237624975462484074250341268042631088236812190943404260711298543236989202666792021597 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G010082E0AtanH1 : Rat := ((822326028160044577838338568546496282675481397232232919284258493178923195409967267289004143038933609 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G010082E0AtanH2 : Rat := ((136041516331136650993322171191022882974203818857830669566844058917844170077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G010082E0AtanH3 : Rat := ((16075783593688342958308786187066518461737131203335 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G010082E0AtanH4 : Rat := ((13297544931377990439069047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G010082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G010082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G010082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G010082E0AtanP1 : Rat := ((71009375881164744321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G010082E0AtanP2 : Rat := ((5042331463032541308989325384293301751041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G010082E0AtanP3 : Rat := ((358052810175901077417817003048751735196909316103944360588161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G010082E0AtanP4 : Rat := ((25425106583087888501329219169524101627917832711208218194295045366651716744583681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G010082E0AtanP5 : Rat := ((1805420950177164074169887736411442782195204818388888005408759553252558200052677508106168729954025601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G010082E0AtanP6 : Rat := ((128201814874859850133895033051517102384205043382541989116944373835256651772422227215766020320418710513833637789853361921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G010082E0AtanH6_exact : hsum (-q11EdgeS000G010082E0AtanDown ^ 2) 6 0 = q11EdgeS000G010082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426706111 : Int) * (8426706111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0AtanDown ^ 2) = (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) := pow_two q11EdgeS000G010082E0AtanDown
  have hBridge8 : (q11EdgeS000G010082E0AtanDown ^ 2) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E0AtanDown ^ 2)) = N3.frac (-71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G010082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G010082E0AtanH5_exact : hsum (-q11EdgeS000G010082E0AtanDown ^ 2) 5 1 = q11EdgeS000G010082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426706111 : Int) * (8426706111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0AtanDown ^ 2) = (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) := pow_two q11EdgeS000G010082E0AtanDown
  have hBridge8 : (q11EdgeS000G010082E0AtanDown ^ 2) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E0AtanDown ^ 2)) = N3.frac (-71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-71009375881164744321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH6)) = q11EdgeS000G010082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082E0AtanDown ^ 2) 5 0 q11EdgeS000G010082E0AtanH6 q11EdgeS000G010082E0AtanH5 q11EdgeS000G010082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0fe77ba4dca59fa0 : q11EdgeS000G010082E0AtanH4 = N3.frac (13297544931377990439069047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanH4_exact : hsum (-q11EdgeS000G010082E0AtanDown ^ 2) 4 2 = q11EdgeS000G010082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426706111 : Int) * (8426706111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0AtanDown ^ 2) = (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) := pow_two q11EdgeS000G010082E0AtanDown
  have hBridge8 : (q11EdgeS000G010082E0AtanDown ^ 2) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E0AtanDown ^ 2)) = N3.frac (-71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E0AtanH4 = N3.frac (13297544931377990439069047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fe77ba4dca59fa0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-71009375881164744321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-71009375881164744321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH5) = N3.frac (-71009375881164744321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-71009375881164744321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297544931377990439069047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH5)) = N3.frac (13297544931377990439069047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297544931377990439069047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297544931377990439069047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH5)) = q11EdgeS000G010082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082E0AtanDown ^ 2) 4 1 q11EdgeS000G010082E0AtanH5 q11EdgeS000G010082E0AtanH4 q11EdgeS000G010082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_987cc545d58da1b7 : q11EdgeS000G010082E0AtanH3 = N3.frac (16075783593688342958308786187066518461737131203335) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanH3_exact : hsum (-q11EdgeS000G010082E0AtanDown ^ 2) 3 3 = q11EdgeS000G010082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426706111 : Int) * (8426706111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0AtanDown ^ 2) = (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) := pow_two q11EdgeS000G010082E0AtanDown
  have hBridge8 : (q11EdgeS000G010082E0AtanDown ^ 2) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E0AtanDown ^ 2)) = N3.frac (-71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E0AtanH3 = N3.frac (16075783593688342958308786187066518461737131203335) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_987cc545d58da1b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082E0AtanH4 = N3.frac (13297544931377990439069047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0fe77ba4dca59fa0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-71009375881164744321 : Int) * (13297544931377990439069047 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-104916707369877418820996116084964925446681343 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH4) = N3.frac (-104916707369877418820996116084964925446681343) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-104916707369877418820996116084964925446681343 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16075783593688342958308786187066518461737131203335 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH4)) = N3.frac (16075783593688342958308786187066518461737131203335) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16075783593688342958308786187066518461737131203335 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16075783593688342958308786187066518461737131203335 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH4)) = q11EdgeS000G010082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082E0AtanDown ^ 2) 3 2 q11EdgeS000G010082E0AtanH4 q11EdgeS000G010082E0AtanH3 q11EdgeS000G010082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_593cc7c350600fc5 : q11EdgeS000G010082E0AtanH2 = N3.frac (136041516331136650993322171191022882974203818857830669566844058917844170077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanH2_exact : hsum (-q11EdgeS000G010082E0AtanDown ^ 2) 2 4 = q11EdgeS000G010082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426706111 : Int) * (8426706111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0AtanDown ^ 2) = (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) := pow_two q11EdgeS000G010082E0AtanDown
  have hBridge8 : (q11EdgeS000G010082E0AtanDown ^ 2) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E0AtanDown ^ 2)) = N3.frac (-71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E0AtanH2 = N3.frac (136041516331136650993322171191022882974203818857830669566844058917844170077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_593cc7c350600fc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082E0AtanH3 = N3.frac (16075783593688342958308786187066518461737131203335) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_987cc545d58da1b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-71009375881164744321 : Int) * (16075783593688342958308786187066518461737131203335 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-1141531359788476918347273236368548902488240318398041703923716337510535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH3) = N3.frac (-1141531359788476918347273236368548902488240318398041703923716337510535) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-1141531359788476918347273236368548902488240318398041703923716337510535 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136041516331136650993322171191022882974203818857830669566844058917844170077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH3)) = N3.frac (136041516331136650993322171191022882974203818857830669566844058917844170077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136041516331136650993322171191022882974203818857830669566844058917844170077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136041516331136650993322171191022882974203818857830669566844058917844170077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH3)) = q11EdgeS000G010082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082E0AtanDown ^ 2) 2 3 q11EdgeS000G010082E0AtanH3 q11EdgeS000G010082E0AtanH2 q11EdgeS000G010082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_75a943d2ce84b396 : q11EdgeS000G010082E0AtanH1 = N3.frac (822326028160044577838338568546496282675481397232232919284258493178923195409967267289004143038933609) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanH1_exact : hsum (-q11EdgeS000G010082E0AtanDown ^ 2) 1 5 = q11EdgeS000G010082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426706111 : Int) * (8426706111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0AtanDown ^ 2) = (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) := pow_two q11EdgeS000G010082E0AtanDown
  have hBridge8 : (q11EdgeS000G010082E0AtanDown ^ 2) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E0AtanDown ^ 2)) = N3.frac (-71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E0AtanH1 = N3.frac (822326028160044577838338568546496282675481397232232919284258493178923195409967267289004143038933609) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75a943d2ce84b396
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082E0AtanH2 = N3.frac (136041516331136650993322171191022882974203818857830669566844058917844170077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_593cc7c350600fc5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-71009375881164744321 : Int) * (136041516331136650993322171191022882974203818857830669566844058917844170077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-9660223168601294581596109593760482186614625026132381784175277543799671859781489945420143882717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH2) = N3.frac (-9660223168601294581596109593760482186614625026132381784175277543799671859781489945420143882717) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-9660223168601294581596109593760482186614625026132381784175277543799671859781489945420143882717 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822326028160044577838338568546496282675481397232232919284258493178923195409967267289004143038933609 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH2)) = N3.frac (822326028160044577838338568546496282675481397232232919284258493178923195409967267289004143038933609) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822326028160044577838338568546496282675481397232232919284258493178923195409967267289004143038933609 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822326028160044577838338568546496282675481397232232919284258493178923195409967267289004143038933609 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH2)) = q11EdgeS000G010082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082E0AtanDown ^ 2) 1 4 q11EdgeS000G010082E0AtanH2 q11EdgeS000G010082E0AtanH1 q11EdgeS000G010082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fc7d8b9ee467445a : q11EdgeS000G010082E0AtanH0 = N3.frac (994146738777449646394263351754729650501237624975462484074250341268042631088236812190943404260711298543236989202666792021597) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanH0_exact : hsum (-q11EdgeS000G010082E0AtanDown ^ 2) 0 6 = q11EdgeS000G010082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8426706111 : Int) * (8426706111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G010082E0AtanDown ^ 2) = (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) := pow_two q11EdgeS000G010082E0AtanDown
  have hBridge8 : (q11EdgeS000G010082E0AtanDown ^ 2) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G010082E0AtanDown ^ 2)) = N3.frac (-71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G010082E0AtanH0 = N3.frac (994146738777449646394263351754729650501237624975462484074250341268042631088236812190943404260711298543236989202666792021597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fc7d8b9ee467445a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G010082E0AtanH1 = N3.frac (822326028160044577838338568546496282675481397232232919284258493178923195409967267289004143038933609) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75a943d2ce84b396
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-71009375881164744321 : Int) * (822326028160044577838338568546496282675481397232232919284258493178923195409967267289004143038933609 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-19464286010160623265529466429921115699105263788568365553511000106703388247047741470056752141766559585732006840992928163 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH1) = N3.frac (-19464286010160623265529466429921115699105263788568365553511000106703388247047741470056752141766559585732006840992928163) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-19464286010160623265529466429921115699105263788568365553511000106703388247047741470056752141766559585732006840992928163 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994146738777449646394263351754729650501237624975462484074250341268042631088236812190943404260711298543236989202666792021597 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH1)) = N3.frac (994146738777449646394263351754729650501237624975462484074250341268042631088236812190943404260711298543236989202666792021597) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994146738777449646394263351754729650501237624975462484074250341268042631088236812190943404260711298543236989202666792021597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994146738777449646394263351754729650501237624975462484074250341268042631088236812190943404260711298543236989202666792021597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G010082E0AtanDown ^ 2)) * q11EdgeS000G010082E0AtanH1)) = q11EdgeS000G010082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G010082E0AtanDown ^ 2) 0 5 q11EdgeS000G010082E0AtanH1 q11EdgeS000G010082E0AtanH0 q11EdgeS000G010082E0AtanH1_exact hBridge33
theorem q11EdgeS000G010082E0AtanP0_exact : (q11EdgeS000G010082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G010082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G010082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G010082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_30d026f79cd49efd : q11EdgeS000G010082E0AtanP1 = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanP1_exact : (q11EdgeS000G010082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G010082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G010082E0AtanP1 = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_30d026f79cd49efd
  have hBridge2 : q11EdgeS000G010082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8426706111 : Int) * (8426706111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E0AtanDown ^ 2) = (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) := pow_two q11EdgeS000G010082E0AtanDown
  have hBridge10 : (q11EdgeS000G010082E0AtanDown ^ 2) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (71009375881164744321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E0AtanP0 * (q11EdgeS000G010082E0AtanDown ^ 2)) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71009375881164744321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (71009375881164744321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082E0AtanP0 * (q11EdgeS000G010082E0AtanDown ^ 2)) = q11EdgeS000G010082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E0AtanDown ^ 2) 0 q11EdgeS000G010082E0AtanP0 q11EdgeS000G010082E0AtanP1 q11EdgeS000G010082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_51e7369687d27b9f : q11EdgeS000G010082E0AtanP2 = N3.frac (5042331463032541308989325384293301751041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanP2_exact : (q11EdgeS000G010082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G010082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G010082E0AtanP2 = N3.frac (5042331463032541308989325384293301751041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51e7369687d27b9f
  have hBridge2 : q11EdgeS000G010082E0AtanP1 = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_30d026f79cd49efd
  have hBridge3 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8426706111 : Int) * (8426706111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E0AtanDown ^ 2) = (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) := pow_two q11EdgeS000G010082E0AtanDown
  have hBridge10 : (q11EdgeS000G010082E0AtanDown ^ 2) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71009375881164744321 : Int) * (71009375881164744321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5042331463032541308989325384293301751041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E0AtanP1 * (q11EdgeS000G010082E0AtanDown ^ 2)) = N3.frac (5042331463032541308989325384293301751041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5042331463032541308989325384293301751041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5042331463032541308989325384293301751041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082E0AtanP1 * (q11EdgeS000G010082E0AtanDown ^ 2)) = q11EdgeS000G010082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E0AtanDown ^ 2) 1 q11EdgeS000G010082E0AtanP1 q11EdgeS000G010082E0AtanP2 q11EdgeS000G010082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_94a6fb7b36e7f64e : q11EdgeS000G010082E0AtanP3 = N3.frac (358052810175901077417817003048751735196909316103944360588161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanP3_exact : (q11EdgeS000G010082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G010082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G010082E0AtanP3 = N3.frac (358052810175901077417817003048751735196909316103944360588161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_94a6fb7b36e7f64e
  have hBridge2 : q11EdgeS000G010082E0AtanP2 = N3.frac (5042331463032541308989325384293301751041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51e7369687d27b9f
  have hBridge3 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8426706111 : Int) * (8426706111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E0AtanDown ^ 2) = (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) := pow_two q11EdgeS000G010082E0AtanDown
  have hBridge10 : (q11EdgeS000G010082E0AtanDown ^ 2) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5042331463032541308989325384293301751041 : Int) * (71009375881164744321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (358052810175901077417817003048751735196909316103944360588161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E0AtanP2 * (q11EdgeS000G010082E0AtanDown ^ 2)) = N3.frac (358052810175901077417817003048751735196909316103944360588161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358052810175901077417817003048751735196909316103944360588161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (358052810175901077417817003048751735196909316103944360588161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082E0AtanP2 * (q11EdgeS000G010082E0AtanDown ^ 2)) = q11EdgeS000G010082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E0AtanDown ^ 2) 2 q11EdgeS000G010082E0AtanP2 q11EdgeS000G010082E0AtanP3 q11EdgeS000G010082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6a608174a825173c : q11EdgeS000G010082E0AtanP4 = N3.frac (25425106583087888501329219169524101627917832711208218194295045366651716744583681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanP4_exact : (q11EdgeS000G010082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G010082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G010082E0AtanP4 = N3.frac (25425106583087888501329219169524101627917832711208218194295045366651716744583681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a608174a825173c
  have hBridge2 : q11EdgeS000G010082E0AtanP3 = N3.frac (358052810175901077417817003048751735196909316103944360588161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_94a6fb7b36e7f64e
  have hBridge3 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8426706111 : Int) * (8426706111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E0AtanDown ^ 2) = (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) := pow_two q11EdgeS000G010082E0AtanDown
  have hBridge10 : (q11EdgeS000G010082E0AtanDown ^ 2) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358052810175901077417817003048751735196909316103944360588161 : Int) * (71009375881164744321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (25425106583087888501329219169524101627917832711208218194295045366651716744583681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E0AtanP3 * (q11EdgeS000G010082E0AtanDown ^ 2)) = N3.frac (25425106583087888501329219169524101627917832711208218194295045366651716744583681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25425106583087888501329219169524101627917832711208218194295045366651716744583681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (25425106583087888501329219169524101627917832711208218194295045366651716744583681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082E0AtanP3 * (q11EdgeS000G010082E0AtanDown ^ 2)) = q11EdgeS000G010082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E0AtanDown ^ 2) 3 q11EdgeS000G010082E0AtanP3 q11EdgeS000G010082E0AtanP4 q11EdgeS000G010082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4967175952662dfd : q11EdgeS000G010082E0AtanP5 = N3.frac (1805420950177164074169887736411442782195204818388888005408759553252558200052677508106168729954025601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanP5_exact : (q11EdgeS000G010082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G010082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G010082E0AtanP5 = N3.frac (1805420950177164074169887736411442782195204818388888005408759553252558200052677508106168729954025601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4967175952662dfd
  have hBridge2 : q11EdgeS000G010082E0AtanP4 = N3.frac (25425106583087888501329219169524101627917832711208218194295045366651716744583681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a608174a825173c
  have hBridge3 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8426706111 : Int) * (8426706111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E0AtanDown ^ 2) = (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) := pow_two q11EdgeS000G010082E0AtanDown
  have hBridge10 : (q11EdgeS000G010082E0AtanDown ^ 2) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25425106583087888501329219169524101627917832711208218194295045366651716744583681 : Int) * (71009375881164744321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1805420950177164074169887736411442782195204818388888005408759553252558200052677508106168729954025601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E0AtanP4 * (q11EdgeS000G010082E0AtanDown ^ 2)) = N3.frac (1805420950177164074169887736411442782195204818388888005408759553252558200052677508106168729954025601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1805420950177164074169887736411442782195204818388888005408759553252558200052677508106168729954025601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1805420950177164074169887736411442782195204818388888005408759553252558200052677508106168729954025601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082E0AtanP4 * (q11EdgeS000G010082E0AtanDown ^ 2)) = q11EdgeS000G010082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E0AtanDown ^ 2) 4 q11EdgeS000G010082E0AtanP4 q11EdgeS000G010082E0AtanP5 q11EdgeS000G010082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_53e09b2f3524411d : q11EdgeS000G010082E0AtanP6 = N3.frac (128201814874859850133895033051517102384205043382541989116944373835256651772422227215766020320418710513833637789853361921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanP6_exact : (q11EdgeS000G010082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G010082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G010082E0AtanP6 = N3.frac (128201814874859850133895033051517102384205043382541989116944373835256651772422227215766020320418710513833637789853361921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_53e09b2f3524411d
  have hBridge2 : q11EdgeS000G010082E0AtanP5 = N3.frac (1805420950177164074169887736411442782195204818388888005408759553252558200052677508106168729954025601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4967175952662dfd
  have hBridge3 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8426706111 : Int) * (8426706111 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (71009375881164744321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G010082E0AtanDown ^ 2) = (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanDown) := pow_two q11EdgeS000G010082E0AtanDown
  have hBridge10 : (q11EdgeS000G010082E0AtanDown ^ 2) = N3.frac (71009375881164744321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1805420950177164074169887736411442782195204818388888005408759553252558200052677508106168729954025601 : Int) * (71009375881164744321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (128201814874859850133895033051517102384205043382541989116944373835256651772422227215766020320418710513833637789853361921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G010082E0AtanP5 * (q11EdgeS000G010082E0AtanDown ^ 2)) = N3.frac (128201814874859850133895033051517102384205043382541989116944373835256651772422227215766020320418710513833637789853361921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128201814874859850133895033051517102384205043382541989116944373835256651772422227215766020320418710513833637789853361921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (128201814874859850133895033051517102384205043382541989116944373835256651772422227215766020320418710513833637789853361921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G010082E0AtanP5 * (q11EdgeS000G010082E0AtanDown ^ 2)) = q11EdgeS000G010082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G010082E0AtanDown ^ 2) 5 q11EdgeS000G010082E0AtanP5 q11EdgeS000G010082E0AtanP6 q11EdgeS000G010082E0AtanP5_exact hBridge19
def q11EdgeS000G010082E0AtanSeries : QI := ⟨((131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961 : Rat) / (5005 * 2 ^ 520)), ((131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G010082E0AtanShifted : QI := ⟨((131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961 : Rat) / (5005 * 2 ^ 520)), ((131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G010082E0AtanPositive : QI := ⟨((512185976575626399923892853831936824849209956598871959604592486053835148761506068551527019071894186990315995262393124494241661212174490223406182508033825231739869503297906173 : Rat) / (95462799072265625 * 2 ^ 520)), ((512185976575924410780144137910006412388238609260014165751517495229216390319742418824628006229092656517578677501924687946469967128721068780751097477227573596082651190633732611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G010082E0AtanValue : QI := ⟨((1718682285049 : Rat) / 1099511627776), ((1718682285051 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dab7ba24ac24eb2c : q11EdgeS000G010082E0AtanSeries.lo = N3.frac (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74e29b0e793b89b1 : q11EdgeS000G010082E0AtanSeries.hi = N3.frac (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanSeries_exact : atser q11EdgeS000G010082E0AtanRatio = q11EdgeS000G010082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G010082E0AtanRatio q11EdgeS000G010082E0AtanDown q11EdgeS000G010082E0AtanUp q11EdgeS000G010082E0AtanH0 q11EdgeS000G010082E0AtanP6 q11EdgeS000G010082E0AtanSeries
    q11EdgeS000G010082E0AtanDown_exact q11EdgeS000G010082E0AtanUp_exact q11EdgeS000G010082E0AtanH0_exact q11EdgeS000G010082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E0AtanDown = N3.frac (8426706111) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G010082E0AtanUp = N3.frac (131667283) (17179869184) := rfl
  have hBridge6 : q11EdgeS000G010082E0AtanH0 = N3.frac (994146738777449646394263351754729650501237624975462484074250341268042631088236812190943404260711298543236989202666792021597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fc7d8b9ee467445a
  have hBridge7 : q11EdgeS000G010082E0AtanP6 = N3.frac (128201814874859850133895033051517102384205043382541989116944373835256651772422227215766020320418710513833637789853361921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_53e09b2f3524411d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (8426706111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8426706111 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G010082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (8426706111 : Int) * (994146738777449646394263351754729650501237624975462484074250341268042631088236812190943404260711298543236989202666792021597 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (8377382398886655604265328101574922919031673307443855939599725528507250328399763725504582083538879336641040534635353273825157483879267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanH0) = N3.frac (8377382398886655604265328101574922919031673307443855939599725528507250328399763725504582083538879336641040534635353273825157483879267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8426706111 : Int) * (128201814874859850133895033051517102384205043382541989116944373835256651772422227215766020320418710513833637789853361921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1080319016847272199391837443247766144481993308948686690405850648644625734744069363351326038980222525965661865601117858693585399231 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanP6) = N3.frac (1080319016847272199391837443247766144481993308948686690405850648644625734744069363351326038980222525965661865601117858693585399231) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1080319016847272199391837443247766144481993308948686690405850648644625734744069363351326038980222525965661865601117858693585399231 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1080319016847272199391837443247766144481993308948686690405850648644625734744069363351326038980222525965661865601117858693585399231 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanP6) / (13 : Rat)) = N3.frac (1080319016847272199391837443247766144481993308948686690405850648644625734744069363351326038980222525965661865601117858693585399231) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((8377382398886655604265328101574922919031673307443855939599725528507250328399763725504582083538879336641040534635353273825157483879267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1080319016847272199391837443247766144481993308948686690405850648644625734744069363351326038980222525965661865601117858693585399231 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanH0) - ((q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanP6) / (13 : Rat))) = N3.frac (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((8377382398886655604265328101574922919031673307443855939599725528507250328399763725504582083538879336641040534635353273825157483879267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1080319016847272199391837443247766144481993308948686690405850648644625734744069363351326038980222525965661865601117858693585399231 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (131659240476389839779580972712072428069778388221549873205080220985155677659134225445931284682946449823503125268638205530818496747003305049695150439558360992831 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanH0) + ((q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanP6) / (13 : Rat))) = N3.frac (131659240476389839779580972712072428069778388221549873205080220985155677659134225445931284682946449823503125268638205530818496747003305049695150439558360992831) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((131667283 : Int) * 1099511627776 - (8426706111 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G010082E0AtanUp - q11EdgeS000G010082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((131659240476389839779580972712072428069778388221549873205080220985155677659134225445931284682946449823503125268638205530818496747003305049695150439558360992831 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanH0) + ((q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G010082E0AtanUp - q11EdgeS000G010082E0AtanDown)) = N3.frac (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G010082E0AtanSeries.lo = N3.frac (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dab7ba24ac24eb2c
  have hBridge52 : q11EdgeS000G010082E0AtanSeries.hi = N3.frac (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74e29b0e793b89b1
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanH0) - ((q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanP6) / (13 : Rat))) = q11EdgeS000G010082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanH0) + ((q11EdgeS000G010082E0AtanDown * q11EdgeS000G010082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G010082E0AtanUp - q11EdgeS000G010082E0AtanDown)) = q11EdgeS000G010082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_15945cfa43da0d69 : q11EdgeS000G010082E0AtanShifted.lo = N3.frac (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d401256ef6f9b6d8 : q11EdgeS000G010082E0AtanShifted.hi = N3.frac (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanShifted_exact : atanS q11EdgeS000G010082E0AtanReduced = q11EdgeS000G010082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G010082E0AtanReduced q11EdgeS000G010082E0AtanRatio q11EdgeS000G010082E0AtanIndex q11EdgeS000G010082E0AtanSeries q11EdgeS000G010082E0AtanShifted
    q11EdgeS000G010082E0AtanIndex_exact q11EdgeS000G010082E0AtanRatio_exact q11EdgeS000G010082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E0AtanSeries.lo = N3.frac (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dab7ba24ac24eb2c
  have hBridge5 : q11EdgeS000G010082E0AtanSeries.hi = N3.frac (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74e29b0e793b89b1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G010082E0AtanSeries.lo) = N3.frac (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G010082E0AtanSeries.hi) = N3.frac (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G010082E0AtanShifted.lo = N3.frac (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15945cfa43da0d69
  have hBridge17 : q11EdgeS000G010082E0AtanShifted.hi = N3.frac (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d401256ef6f9b6d8
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G010082E0AtanSeries.lo) = q11EdgeS000G010082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G010082E0AtanSeries.hi) = q11EdgeS000G010082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G010082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1897cc8595972ea0 : q11EdgeS000G010082E0AtanPositive.lo = N3.frac (512185976575626399923892853831936824849209956598871959604592486053835148761506068551527019071894186990315995262393124494241661212174490223406182508033825231739869503297906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a65e32963b5cf2c5 : q11EdgeS000G010082E0AtanPositive.hi = N3.frac (512185976575924410780144137910006412388238609260014165751517495229216390319742418824628006229092656517578677501924687946469967128721068780751097477227573596082651190633732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G010082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G010082E0AtanPositive_exact : atanP q11EdgeS000G010082E0AtanMagnitude = q11EdgeS000G010082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G010082E0AtanMagnitude q11EdgeS000G010082E0AtanReduced q11EdgeS000G010082E0AtanShifted q11EdgeS000G010082E0AtanPositive
    q11EdgeS000G010082E0AtanReduced_exact q11EdgeS000G010082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E0AtanMagnitude = N3.frac (12031951290111412186921) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (1 : Int) * 92213410850000000000 < (12031951290111412186921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11939737879261412186920 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G010082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G010082E0AtanShifted.lo = N3.frac (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_15945cfa43da0d69
  have hBridge24 : q11EdgeS000G010082E0AtanShifted.hi = N3.frac (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d401256ef6f9b6d8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (131659240492014191273912513830137322204893185581821606909118401595205758242059210998724211611648581869335902584293139321081136894595022167969988307516343323711 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512185976575626399923892853831936824849209956598871959604592486053835148761506068551527019071894186990315995262393124494241661212174490223406182508033825231739869503297906173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082E0AtanShifted.hi) = N3.frac (512185976575626399923892853831936824849209956598871959604592486053835148761506068551527019071894186990315995262393124494241661212174490223406182508033825231739869503297906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (131659240476389839779580971880226785097378794689835041904300289734020829768645473833426285226584634070569715488117155516047151753443668536834399245497603584961 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512185976575924410780144137910006412388238609260014165751517495229216390319742418824628006229092656517578677501924687946469967128721068780751097477227573596082651190633732611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082E0AtanShifted.lo) = N3.frac (512185976575924410780144137910006412388238609260014165751517495229216390319742418824628006229092656517578677501924687946469967128721068780751097477227573596082651190633732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G010082E0AtanPositive.lo = N3.frac (512185976575626399923892853831936824849209956598871959604592486053835148761506068551527019071894186990315995262393124494241661212174490223406182508033825231739869503297906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1897cc8595972ea0
  have hBridge46 : q11EdgeS000G010082E0AtanPositive.hi = N3.frac (512185976575924410780144137910006412388238609260014165751517495229216390319742418824628006229092656517578677501924687946469967128721068780751097477227573596082651190633732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a65e32963b5cf2c5
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (512185976575626399923892853831936824849209956598871959604592486053835148761506068551527019071894186990315995262393124494241661212174490223406182508033825231739869503297906173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512185976575626399923892853831936824849209956598871959604592486053835148761506068551527019071894186990315995262393124494241661212174490223406182508033825231739869503297906173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G010082E0AtanShifted.hi) = q11EdgeS000G010082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (512185976575924410780144137910006412388238609260014165751517495229216390319742418824628006229092656517578677501924687946469967128721068780751097477227573596082651190633732611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512185976575924410780144137910006412388238609260014165751517495229216390319742418824628006229092656517578677501924687946469967128721068780751097477227573596082651190633732611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G010082E0AtanShifted.lo) = q11EdgeS000G010082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G010082E0AtanValue_exact : atanI q11EdgeS000G010082E0AtanArgument = q11EdgeS000G010082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G010082E0AtanArgument q11EdgeS000G010082E0AtanMagnitude q11EdgeS000G010082E0AtanPositive q11EdgeS000G010082E0AtanValue
    q11EdgeS000G010082E0AtanMagnitude_exact q11EdgeS000G010082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E0AtanArgument = N3.frac (12031951290111412186921) (92213410850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (92213410850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92213410849999999999 rfl
  have hInt7 : (0 : Int) * 92213410850000000000 ≤ (12031951290111412186921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031951290111412186921 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G010082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G010082E0AtanPositive.lo = N3.frac (512185976575626399923892853831936824849209956598871959604592486053835148761506068551527019071894186990315995262393124494241661212174490223406182508033825231739869503297906173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1897cc8595972ea0
  have hBridge10 : q11EdgeS000G010082E0AtanPositive.hi = N3.frac (512185976575924410780144137910006412388238609260014165751517495229216390319742418824628006229092656517578677501924687946469967128721068780751097477227573596082651190633732611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a65e32963b5cf2c5
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1718682285049 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (512185976575626399923892853831936824849209956598871959604592486053835148761506068551527019071894186990315995262393124494241661212174490223406182508033825231739869503297906173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35872555460378960099455545006461257195596359313836678446310130613785232725958335796746091046324892305924203796930834593662512878534514878410313888657995768901416527748661248 rfl
  have hInt13 : (512185976575626399923892853831936824849209956598871959604592486053835148761506068551527019071894186990315995262393124494241661212174490223406182508033825231739869503297906173 : Int) * 1099511627776 < ((1718682285049 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 291793844390024841088864743645981417941289509495074106980967335332637760294149587147069245195498113824879553284237928514360134501708612966227871723038541831098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G010082E0AtanPositive.lo) = N3.frac (1718682285049) 1099511627776 := root129_rdn_cert (1718682285049 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1718682285051 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (512185976575924410780144137910006412388238609260014165751517495229216390319742418824628006229092656517578677501924687946469967128721068780751097477227573596082651190633732611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35872557261744060879618915192338399415291714526195748446197035739670428216418949296690780621026844902314913805536724170660067608056605488299286678430867647319828135344603135 rfl
  have hInt17 : (512185976575924410780144137910006412388238609260014165751517495229216390319742418824628006229092656517578677501924687946469967128721068780751097477227573596082651190633732611 : Int) * 1099511627776 ≤ (1718682285051 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 291793842588659740308701373460104275721594154282715036981080430206752564803688973647124555620796161228488843275632038937362579772186522356338898933265669952680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G010082E0AtanPositive.hi) = N3.frac (1718682285051) 1099511627776 := root129_rup_cert (1718682285051 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G010082E0AtanValue.lo = N3.frac (1718682285049) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G010082E0AtanValue.hi = N3.frac (1718682285051) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1718682285049 : Int) * 1099511627776 = (1718682285049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G010082E0AtanPositive.lo) = q11EdgeS000G010082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1718682285051 : Int) * 1099511627776 = (1718682285051 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G010082E0AtanPositive.hi) = q11EdgeS000G010082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G010082E0 : EV := ⟨⟨((-72708491567 : Rat) / 274877906944), ((-290833966015 : Rat) / 1099511627776)⟩, ⟨((1930945424179 : Rat) / 2199023255552), ((482736356097 : Rat) / 549755813888)⟩, ⟨((1718682285049 : Rat) / 1099511627776), ((1718682285051 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G010082E0AtU_exact : edge q11EdgeS000G010082E0U q11EdgeS000G010082Y = q11EdgeS000G010082E0 := by
  refine q11Edge082_exact q11EdgeS000G010082E0U q11EdgeS000G010082Y q11EdgeS000G010082E0LogArgument q11EdgeS000G010082E0AtanArgument q11EdgeS000G010082E0LogValue q11EdgeS000G010082E0AtanValue q11EdgeS000G010082E0
    q11EdgeS000G010082E0LogArgument_exact q11EdgeS000G010082E0AtanArgument_exact q11EdgeS000G010082E0LogValue_exact q11EdgeS000G010082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G010082E0U = N3.frac (12031951290111412186921) (5000324300190331645000) := rfl
  have hBridge5 : q11EdgeS000G010082Y = N3.frac (18442682170000000) (1000064860038066329) := rfl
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
  have hInt17 : 0 < (5000324300190331645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000324300190331644999 rfl
  have hInt18 : (0 : Int) * 5000324300190331645000 ≤ (12031951290111412186921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031951290111412186921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G010082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000064860038066329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000064860038066328 rfl
  have hInt22 : (0 : Int) * 1000064860038066329 ≤ (18442682170000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18442682170000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G010082E0LogValue.lo = N3.frac (1930945424179) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G010082E0LogValue.hi = N3.frac (482736356097) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930945424179 : Int) * (2199023255552 : Int) = (1930945424179 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.lo) = N3.frac (1930945424179) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (482736356097 : Int) * (549755813888 : Int) = (482736356097 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.hi) = N3.frac (482736356097) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G010082E0AtanValue.lo = N3.frac (1718682285049) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G010082E0AtanValue.hi = N3.frac (1718682285051) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930945424179 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268077831373 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268077831373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031951290111412186921 : Int) * (-268077831373 : Int) * (10995829421420319227222467543040000 : Int) = (-3225499409038636958628304994072533 : Int) * 5000324300190331645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3225499409038636958628304994072533) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (18442682170000000 : Int) * (1718682285049 : Int) * (8590491735484624396267552768 : Int) = (247633680737250389658828125 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G010082Y * q11EdgeS000G010082E0AtanValue.lo) = N3.frac (247633680737250389658828125) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995829421420319227222467543040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3225499409038636958628304994072533 : Int) * 8590491735484624396267552768 + (247633680737250389658828125 : Int) * 10995829421420319227222467543040000) * (10995829421420319227222467543040000 : Int) = (-2908528297694956459865004994072533 : Int) * 10995829421420319227222467543040000 * 8590491735484624396267552768 := rfl
  have hBridge57 : ((q11EdgeS000G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082E0AtanValue.lo)) = N3.frac (-2908528297694956459865004994072533) (10995829421420319227222467543040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((482736356097 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67019457791 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.hi) - (1 : Rat)) = N3.frac (-67019457791) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000324300190331645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (211458258104236908215816683520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031951290111412186921 : Int) * (-67019457791 : Int) * (211458258104236908215816683520000 : Int) = (-62028834740845368057596535519347 : Int) * 5000324300190331645000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.hi) - (1 : Rat))) = N3.frac (-62028834740845368057596535519347) (211458258104236908215816683520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000064860038066329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (18442682170000000 : Int) * (1718682285051 : Int) * (8590491735484624396267552768 : Int) = (247633680737538556567734375 : Int) * 1000064860038066329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G010082Y * q11EdgeS000G010082E0AtanValue.hi) = N3.frac (247633680737538556567734375) (8590491735484624396267552768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (211458258104236908215816683520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590491735484624396267552768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748957355355079806805616885760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-62028834740845368057596535519347 : Int) * 8590491735484624396267552768 + (247633680737538556567734375 : Int) * 211458258104236908215816683520000) * (2748957355355079806805616885760000 : Int) = (-727132073794977446647079961751511 : Int) * 211458258104236908215816683520000 * 8590491735484624396267552768 := rfl
  have hBridge77 : ((q11EdgeS000G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082E0AtanValue.hi)) = N3.frac (-727132073794977446647079961751511) (2748957355355079806805616885760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995829421420319227222467543040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-290833966268 : Int) * 10995829421420319227222467543040000 ≤ (-2908528297694956459865004994072533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6899192888192898493160207933243392 rfl
  have hInt80 : (-2908528297694956459865004994072533 : Int) * 1099511627776 < ((-290833966268 : Int)+1) * 10995829421420319227222467543040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4096636533227420734062259609796607 rfl
  have hBridge81 : (rdn ((q11EdgeS000G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082E0AtanValue.lo))) = N3.frac (-290833966268) 1099511627776 := root129_rdn_cert (-290833966268 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748957355355079806805616885760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-290833966015 : Int)-1) * 2748957355355079806805616885760000 < (-727132073794977446647079961751511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318310089333544728403914694590463 rfl
  have hInt84 : (-727132073794977446647079961751511 : Int) * 1099511627776 ≤ (-290833966015 : Int) * 2748957355355079806805616885760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2430647266021535078401702191169536 rfl
  have hBridge85 : (rup ((q11EdgeS000G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082E0AtanValue.hi))) = N3.frac (-290833966015) 1099511627776 := root129_rup_cert (-290833966015 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G010082E0.g.lo = N3.frac (-72708491567) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-290833966268 : Int) * 274877906944 = (-72708491567 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082E0AtanValue.lo))) = q11EdgeS000G010082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G010082E0.g.hi = N3.frac (-290833966015) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-290833966015 : Int) * 1099511627776 = (-290833966015 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G010082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G010082Y * q11EdgeS000G010082E0AtanValue.hi))) = q11EdgeS000G010082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G010082E0.l.lo = N3.frac (1930945424179) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930945424179 : Int) * 2199023255552 = (1930945424179 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.lo) = q11EdgeS000G010082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G010082E0.l.hi = N3.frac (482736356097) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (482736356097 : Int) * 549755813888 = (482736356097 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G010082E0LogValue.hi) = q11EdgeS000G010082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G010082E0.a.lo = N3.frac (1718682285049) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1718682285049 : Int) * 1099511627776 = (1718682285049 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G010082E0AtanValue.lo = q11EdgeS000G010082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G010082E0.a.hi = N3.frac (1718682285051) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1718682285051 : Int) * 1099511627776 = (1718682285051 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G010082E0AtanValue.hi = q11EdgeS000G010082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G010082E0_exact : edge (q11EdgeS000G010082X) q11EdgeS000G010082Y = q11EdgeS000G010082E0 := by
  rw [q11EdgeS000G010082E0U_exact]
  exact q11EdgeS000G010082E0AtU_exact

end Li2Lean.P0.Q11Data
end
