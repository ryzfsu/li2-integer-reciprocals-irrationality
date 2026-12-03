/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G006.Coordinates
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
def q11EdgeS003G006082E0U : Rat := ((12024885696423143006929 : Rat) / 5047365536463761605000)
def q11EdgeS003G006082E0LogArgument : Rat := ((145839824060889958162847471979480915742011041 : Rat) / 25475898858682115980209165386272176025000000)
def q11EdgeS003G006082E0AtanArgument : Rat := ((12024885696423143006929 : Rat) / 1114427229050000000000)
theorem q11EdgeS003G006082E0U_exact : q11EdgeS003G006082X = q11EdgeS003G006082E0U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : q11EdgeS003G006082E0U = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12024885696423143006929 : Int) * 5047365536463761605000 = (12024885696423143006929 : Int) * 5047365536463761605000 := rfl
  have hBridge6 : q11EdgeS003G006082X = q11EdgeS003G006082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G006082E0LogArgument_exact : q11EdgeS003G006082E0U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082E0LogArgument := by
  have hBridge1 : q11EdgeS003G006082E0U = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hInt2 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12024885696423143006929 : Int) * (12024885696423143006929 : Int) * (25475898858682115980209165386272176025000000 : Int) = (144597876012041896998944971979480915742011041 : Int) * 5047365536463761605000 * 5047365536463761605000 := rfl
  have hBridge6 : (q11EdgeS003G006082E0U * q11EdgeS003G006082E0U) = N3.frac (144597876012041896998944971979480915742011041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0U ^ 2) = (q11EdgeS003G006082E0U * q11EdgeS003G006082E0U) := pow_two q11EdgeS003G006082E0U
  have hBridge8 : (q11EdgeS003G006082E0U ^ 2) = N3.frac (144597876012041896998944971979480915742011041) (25475898858682115980209165386272176025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt10 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222885445810000000 : Int) * (222885445810000000 : Int) * (1019035954347284639208366615450887041 : Int) = (49677921953922446556100000000000000 : Int) * 1009473107292752321 * 1009473107292752321 := rfl
  have hBridge14 : (q11EdgeS003G006082Y * q11EdgeS003G006082Y) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G006082Y ^ 2) = (q11EdgeS003G006082Y * q11EdgeS003G006082Y) := pow_two q11EdgeS003G006082Y
  have hBridge16 : (q11EdgeS003G006082Y ^ 2) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := hBridge15.trans hBridge14
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144597876012041896998944971979480915742011041 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 25475898858682115980209165386272176025000000) * (25475898858682115980209165386272176025000000 : Int) = (145839824060889958162847471979480915742011041 : Int) * 25475898858682115980209165386272176025000000 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082E0U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (145839824060889958162847471979480915742011041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082E0LogArgument = N3.frac (145839824060889958162847471979480915742011041) (25475898858682115980209165386272176025000000) := rfl
  have hInt23 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145839824060889958162847471979480915742011041 : Int) * 25475898858682115980209165386272176025000000 = (145839824060889958162847471979480915742011041 : Int) * 25475898858682115980209165386272176025000000 := rfl
  have hBridge26 : ((q11EdgeS003G006082E0U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082E0AtanArgument_exact : q11EdgeS003G006082E0U / q11EdgeS003G006082Y = q11EdgeS003G006082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G006082E0U = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12024885696423143006929 : Int) * 1009473107292752321 * (1114427229050000000000 : Int) = (12024885696423143006929 : Int) * 5047365536463761605000 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082E0U / q11EdgeS003G006082Y) = N3.frac (12024885696423143006929) (1114427229050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082E0AtanArgument = N3.frac (12024885696423143006929) (1114427229050000000000) := rfl
  have hInt10 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12024885696423143006929 : Int) * 1114427229050000000000 = (12024885696423143006929 : Int) * 1114427229050000000000 := rfl
  have hBridge13 : (q11EdgeS003G006082E0U / q11EdgeS003G006082Y) = q11EdgeS003G006082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082E0LogK : Int := 3
def q11EdgeS003G006082E0LogDown : Rat := ((196696423791 : Rat) / 274877906944)
def q11EdgeS003G006082E0LogUp : Rat := ((786785695165 : Rat) / 1099511627776)
def q11EdgeS003G006082E0LogY : Rat := ((-78181483153 : Rat) / 471574330735)
theorem q11EdgeS003G006082E0LogK_exact : logRed q11EdgeS003G006082E0LogArgument = q11EdgeS003G006082E0LogK := by
  have hBridge1 : q11EdgeS003G006082E0LogArgument = N3.frac (145839824060889958162847471979480915742011041) (25475898858682115980209165386272176025000000) := rfl
  have hInt2 : (25475898858682115980209165386272176025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7540857017901679118051785019041627060833439 : Int) * 145839824060889958162847471979480915742011041 + (43168536147030351499799047670308724117747976 : Int) * 25475898858682115980209165386272176025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082E0LogArgument.num = (145839824060889958162847471979480915742011041 : Int) ∧ q11EdgeS003G006082E0LogArgument.den = (25475898858682115980209165386272176025000000 : Nat) := N3.canonical hInt2 (-7540857017901679118051785019041627060833439) (43168536147030351499799047670308724117747976) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145839824060889958162847471979480915742011041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145839824060889958162847471979480915742011041 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145839824060889958162847471979480915742011041 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25475898858682115980209165386272176025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25475898858682115980209165386272176025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25475898858682115980209165386272176025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101903595434728463920836661545088704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145839824060889958162847471979480915742011041 : Int) * 1 * (101903595434728463920836661545088704100000000 : Int) = (145839824060889958162847471979480915742011041 : Int) * 25475898858682115980209165386272176025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082E0LogArgument / pow2z (2 : Int)) = N3.frac (145839824060889958162847471979480915742011041) (101903595434728463920836661545088704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (101903595434728463920836661545088704100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101903595434728463920836661545088704099999999 rfl
  have hInt41 : (4 : Int) * 101903595434728463920836661545088704100000000 < (145839824060889958162847471979480915742011041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29905090443756018805195769758087930826033122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G006082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G006082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145839824060889958162847471979480915742011041 : Int) - (Nat.log2 25475898858682115980209165386272176025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G006082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G006082E0LogDown_exact : rdn (q11EdgeS003G006082E0LogArgument / pow2z q11EdgeS003G006082E0LogK) = q11EdgeS003G006082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G006082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G006082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E0LogArgument = N3.frac (145839824060889958162847471979480915742011041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203807190869456927841673323090177408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145839824060889958162847471979480915742011041 : Int) * 1 * (203807190869456927841673323090177408200000000 : Int) = (145839824060889958162847471979480915742011041 : Int) * 25475898858682115980209165386272176025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E0LogArgument / pow2z q11EdgeS003G006082E0LogK) = N3.frac (145839824060889958162847471979480915742011041) (203807190869456927841673323090177408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203807190869456927841673323090177408200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (786785695164 : Int) * 203807190869456927841673323090177408200000000 ≤ (145839824060889958162847471979480915742011041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106865891778230766866405768300868612874274816 rfl
  have hInt18 : (145839824060889958162847471979480915742011041 : Int) * 1099511627776 < ((786785695164 : Int)+1) * 203807190869456927841673323090177408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96941299091226160975267554789308795325725183 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082E0LogArgument / pow2z q11EdgeS003G006082E0LogK)) = N3.frac (786785695164) 1099511627776 := root129_rdn_cert (786785695164 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082E0LogDown = N3.frac (196696423791) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (786785695164 : Int) * 274877906944 = (196696423791 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082E0LogArgument / pow2z q11EdgeS003G006082E0LogK)) = q11EdgeS003G006082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082E0LogUp_exact : rup (q11EdgeS003G006082E0LogArgument / pow2z q11EdgeS003G006082E0LogK) = q11EdgeS003G006082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G006082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G006082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E0LogArgument = N3.frac (145839824060889958162847471979480915742011041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (203807190869456927841673323090177408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145839824060889958162847471979480915742011041 : Int) * 1 * (203807190869456927841673323090177408200000000 : Int) = (145839824060889958162847471979480915742011041 : Int) * 25475898858682115980209165386272176025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E0LogArgument / pow2z q11EdgeS003G006082E0LogK) = N3.frac (145839824060889958162847471979480915742011041) (203807190869456927841673323090177408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (203807190869456927841673323090177408200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((786785695165 : Int)-1) * 203807190869456927841673323090177408200000000 < (145839824060889958162847471979480915742011041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106865891778230766866405768300868612874274815 rfl
  have hInt18 : (145839824060889958162847471979480915742011041 : Int) * 1099511627776 ≤ (786785695165 : Int) * 203807190869456927841673323090177408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96941299091226160975267554789308795325725184 rfl
  have hBridge19 : (rup (q11EdgeS003G006082E0LogArgument / pow2z q11EdgeS003G006082E0LogK)) = N3.frac (786785695165) 1099511627776 := root129_rup_cert (786785695165 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082E0LogUp = N3.frac (786785695165) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (786785695165 : Int) * 1099511627776 = (786785695165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082E0LogArgument / pow2z q11EdgeS003G006082E0LogK)) = q11EdgeS003G006082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082E0LogY_exact : logCoordinate q11EdgeS003G006082E0LogDown = q11EdgeS003G006082E0LogY := by
  have hBridge1 : q11EdgeS003G006082E0LogDown = N3.frac (196696423791) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((196696423791 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-78181483153 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082E0LogDown - (1 : Rat)) = N3.frac (-78181483153) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((196696423791 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (471574330735 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082E0LogDown + (1 : Rat)) = N3.frac (471574330735) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-78181483153 : Int) * 274877906944 * (471574330735 : Int) = (-78181483153 : Int) * 274877906944 * (471574330735 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082E0LogDown - (1 : Rat)) / (q11EdgeS003G006082E0LogDown + (1 : Rat))) = N3.frac (-78181483153) (471574330735) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082E0LogDown = ((q11EdgeS003G006082E0LogDown - (1 : Rat)) / (q11EdgeS003G006082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082E0LogDown = N3.frac (-78181483153) (471574330735) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt23 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-78181483153 : Int) * 471574330735 = (-78181483153 : Int) * 471574330735 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082E0LogDown = q11EdgeS003G006082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082E0LogH0 : Rat := ((380418807547663222569827671384675252890409254268390179725587513110839130130575645804687481539090113470509041345869660412 : Rat) / 376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125)
def q11EdgeS003G006082E0LogH1 : Rat := ((574458019091219787535040004914239323184922747759404799129011499201843246442736038323532174646343 : Rat) / 1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125)
def q11EdgeS003G006082E0LogH2 : Rat := ((1554857753212365129450438440719793954639495098907565038911634751320464352 : Rat) / 7621389844884153928687195453625969352309507583869613508780929279368703125)
def q11EdgeS003G006082E0LogH3 : Rat := ((5002955117481942292473596017478468781832279395503 : Rat) / 34271559164507997209236002263812326773657669083125)
def q11EdgeS003G006082E0LogH4 : Rat := ((2501216942261820227435156 : Rat) / 22015852591408153398382275)
def q11EdgeS003G006082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082E0LogP1 : Rat := ((6112344308002822821409 : Rat) / 222382349408163165640225)
def q11EdgeS003G006082E0LogP2 : Rat := ((37360752939574506976743611348264707108745281 : Rat) / 49453909328294368267295818562499750034138050625)
def q11EdgeS003G006082E0LogP3 : Rat := ((228361785572907968394459291801574559904644212312436228670334520929 : Rat) / 10997676543844377963473586513168786944169563613087465380636261586390625)
def q11EdgeS003G006082E0LogP4 : Rat := ((1395825860211925164161029822924635901716633536740671682607149103839517862020870139768961 : Rat) / 2445689147851160734783862410563594620906122594319731696119645121937362385265094000475062890625)
def q11EdgeS003G006082E0LogP5 : Rat := ((8531768251629504618003078297202145761337751568435649164279509381067481462814368331145123623659336645424486049 : Rat) / 543878098621189651336675379270050839528032577055891523778015916250184874894459152645549565902675557590695967275390625)
def q11EdgeS003G006082E0LogP6 : Rat := ((52149105110046797934788156221153631425944377746701555443176119565500164440269811555437298539348448532166988779836001573111939023041 : Rat) / 120948889363024822294352120537114858951128270900049842958018256902619268771131583803192977097698040867612858131927196494441314760215087890625)
theorem q11EdgeS003G006082E0LogH6_exact : hsum (q11EdgeS003G006082E0LogY ^ 2) 6 0 = q11EdgeS003G006082E0LogH6 := by
  have hBridge1 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt2 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge6 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge8 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082E0LogH5_exact : hsum (q11EdgeS003G006082E0LogY ^ 2) 5 1 = q11EdgeS003G006082E0LogH5 := by
  have hBridge1 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt2 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge6 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge8 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6112344308002822821409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 222382349408163165640225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH6)) = q11EdgeS003G006082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082E0LogY ^ 2) 5 0 q11EdgeS003G006082E0LogH6 q11EdgeS003G006082E0LogH5 q11EdgeS003G006082E0LogH6_exact hBridge32
theorem q11EdgeS003G006082E0LogH4_exact : hsum (q11EdgeS003G006082E0LogY ^ 2) 4 2 = q11EdgeS003G006082E0LogH4 := by
  have hBridge1 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt2 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge6 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge8 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E0LogH4 = N3.frac (2501216942261820227435156) (22015852591408153398382275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2446205843489794822042475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6112344308002822821409 : Int) * (1 : Int) * (2446205843489794822042475 : Int) = (6112344308002822821409 : Int) * 222382349408163165640225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH5) = N3.frac (6112344308002822821409) (2446205843489794822042475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2446205843489794822042475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22015852591408153398382275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2446205843489794822042475 + (6112344308002822821409 : Int) * 9) * (22015852591408153398382275 : Int) = (2501216942261820227435156 : Int) * 9 * 2446205843489794822042475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH5)) = N3.frac (2501216942261820227435156) (22015852591408153398382275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22015852591408153398382275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22015852591408153398382275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2501216942261820227435156 : Int) * 22015852591408153398382275 = (2501216942261820227435156 : Int) * 22015852591408153398382275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH5)) = q11EdgeS003G006082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082E0LogY ^ 2) 4 1 q11EdgeS003G006082E0LogH5 q11EdgeS003G006082E0LogH4 q11EdgeS003G006082E0LogH5_exact hBridge32
theorem q11EdgeS003G006082E0LogH3_exact : hsum (q11EdgeS003G006082E0LogY ^ 2) 3 3 = q11EdgeS003G006082E0LogH3 := by
  have hBridge1 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt2 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge6 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge8 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E0LogH3 = N3.frac (5002955117481942292473596017478468781832279395503) (34271559164507997209236002263812326773657669083125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082E0LogH4 = N3.frac (2501216942261820227435156) (22015852591408153398382275) := rfl
  have hInt19 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22015852591408153398382275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4895937023501142458462286037687475253379667011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6112344308002822821409 : Int) * (2501216942261820227435156 : Int) * (4895937023501142458462286037687475253379667011875 : Int) = (15288299140114262001615711398713361207516054804 : Int) * 222382349408163165640225 * 22015852591408153398382275 := rfl
  have hBridge23 : ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH4) = N3.frac (15288299140114262001615711398713361207516054804) (4895937023501142458462286037687475253379667011875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4895937023501142458462286037687475253379667011875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34271559164507997209236002263812326773657669083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4895937023501142458462286037687475253379667011875 + (15288299140114262001615711398713361207516054804 : Int) * 7) * (34271559164507997209236002263812326773657669083125 : Int) = (5002955117481942292473596017478468781832279395503 : Int) * 7 * 4895937023501142458462286037687475253379667011875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH4)) = N3.frac (5002955117481942292473596017478468781832279395503) (34271559164507997209236002263812326773657669083125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34271559164507997209236002263812326773657669083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34271559164507997209236002263812326773657669083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5002955117481942292473596017478468781832279395503 : Int) * 34271559164507997209236002263812326773657669083125 = (5002955117481942292473596017478468781832279395503 : Int) * 34271559164507997209236002263812326773657669083125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH4)) = q11EdgeS003G006082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082E0LogY ^ 2) 3 2 q11EdgeS003G006082E0LogH4 q11EdgeS003G006082E0LogH3 q11EdgeS003G006082E0LogH4_exact hBridge32
theorem q11EdgeS003G006082E0LogH2_exact : hsum (q11EdgeS003G006082E0LogY ^ 2) 2 4 = q11EdgeS003G006082E0LogH2 := by
  have hBridge1 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt2 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge6 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge8 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E0LogH2 = N3.frac (1554857753212365129450438440719793954639495098907565038911634751320464352) (7621389844884153928687195453625969352309507583869613508780929279368703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082E0LogH3 = N3.frac (5002955117481942292473596017478468781832279395503) (34271559164507997209236002263812326773657669083125) := rfl
  have hInt19 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34271559164507997209236002263812326773657669083125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7621389844884153928687195453625969352309507583869613508780929279368703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6112344308002822821409 : Int) * (5002955117481942292473596017478468781832279395503 : Int) * (7621389844884153928687195453625969352309507583869613508780929279368703125 : Int) = (30579784235534343712999349994600084177593582133642337155448895446723727 : Int) * 222382349408163165640225 * 34271559164507997209236002263812326773657669083125 := rfl
  have hBridge23 : ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH3) = N3.frac (30579784235534343712999349994600084177593582133642337155448895446723727) (7621389844884153928687195453625969352309507583869613508780929279368703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7621389844884153928687195453625969352309507583869613508780929279368703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7621389844884153928687195453625969352309507583869613508780929279368703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7621389844884153928687195453625969352309507583869613508780929279368703125 + (30579784235534343712999349994600084177593582133642337155448895446723727 : Int) * 5) * (7621389844884153928687195453625969352309507583869613508780929279368703125 : Int) = (1554857753212365129450438440719793954639495098907565038911634751320464352 : Int) * 5 * 7621389844884153928687195453625969352309507583869613508780929279368703125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH3)) = N3.frac (1554857753212365129450438440719793954639495098907565038911634751320464352) (7621389844884153928687195453625969352309507583869613508780929279368703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7621389844884153928687195453625969352309507583869613508780929279368703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7621389844884153928687195453625969352309507583869613508780929279368703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1554857753212365129450438440719793954639495098907565038911634751320464352 : Int) * 7621389844884153928687195453625969352309507583869613508780929279368703125 = (1554857753212365129450438440719793954639495098907565038911634751320464352 : Int) * 7621389844884153928687195453625969352309507583869613508780929279368703125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH3)) = q11EdgeS003G006082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082E0LogY ^ 2) 2 3 q11EdgeS003G006082E0LogH3 q11EdgeS003G006082E0LogH2 q11EdgeS003G006082E0LogH3_exact hBridge32
theorem q11EdgeS003G006082E0LogH1_exact : hsum (q11EdgeS003G006082E0LogY ^ 2) 1 5 = q11EdgeS003G006082E0LogH1 := by
  have hBridge1 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt2 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge6 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge8 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E0LogH1 = N3.frac (574458019091219787535040004914239323184922747759404799129011499201843246442736038323532174646343) (1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082E0LogH2 = N3.frac (1554857753212365129450438440719793954639495098907565038911634751320464352) (7621389844884153928687195453625969352309507583869613508780929279368703125) := rfl
  have hInt19 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7621389844884153928687195453625969352309507583869613508780929279368703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6112344308002822821409 : Int) * (1554857753212365129450438440719793954639495098907565038911634751320464352 : Int) * (1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125 : Int) = (9503825937601657799967788074048965755608428471546777325373476034312535446499324213792646911968 : Int) * 222382349408163165640225 * 7621389844884153928687195453625969352309507583869613508780929279368703125 := rfl
  have hBridge23 : ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH2) = N3.frac (9503825937601657799967788074048965755608428471546777325373476034312535446499324213792646911968) (1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125 + (9503825937601657799967788074048965755608428471546777325373476034312535446499324213792646911968 : Int) * 3) * (1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125 : Int) = (574458019091219787535040004914239323184922747759404799129011499201843246442736038323532174646343 : Int) * 3 * 1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH2)) = N3.frac (574458019091219787535040004914239323184922747759404799129011499201843246442736038323532174646343) (1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (574458019091219787535040004914239323184922747759404799129011499201843246442736038323532174646343 : Int) * 1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125 = (574458019091219787535040004914239323184922747759404799129011499201843246442736038323532174646343 : Int) * 1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH2)) = q11EdgeS003G006082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082E0LogY ^ 2) 1 4 q11EdgeS003G006082E0LogH2 q11EdgeS003G006082E0LogH1 q11EdgeS003G006082E0LogH2_exact hBridge32
theorem q11EdgeS003G006082E0LogH0_exact : hsum (q11EdgeS003G006082E0LogY ^ 2) 0 6 = q11EdgeS003G006082E0LogH0 := by
  have hBridge1 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt2 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge6 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge8 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082E0LogH0 = N3.frac (380418807547663222569827671384675252890409254268390179725587513110839130130575645804687481539090113470509041345869660412) (376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082E0LogH1 = N3.frac (574458019091219787535040004914239323184922747759404799129011499201843246442736038323532174646343) (1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125) := rfl
  have hInt19 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6112344308002822821409 : Int) * (574458019091219787535040004914239323184922747759404799129011499201843246442736038323532174646343 : Int) * (376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125 : Int) = (3511285203178794193511633550530021097482678368657353747422483149461011828715453021321632368535952060156736024023957287 : Int) * 222382349408163165640225 * 1694862579460854389205216650520571072287942957863574065410914069502592132988710142329218583203125 := rfl
  have hBridge23 : ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH1) = N3.frac (3511285203178794193511633550530021097482678368657353747422483149461011828715453021321632368535952060156736024023957287) (376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125 + (3511285203178794193511633550530021097482678368657353747422483149461011828715453021321632368535952060156736024023957287 : Int) * 1) * (376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125 : Int) = (380418807547663222569827671384675252890409254268390179725587513110839130130575645804687481539090113470509041345869660412 : Int) * 1 * 376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH1)) = N3.frac (380418807547663222569827671384675252890409254268390179725587513110839130130575645804687481539090113470509041345869660412) (376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (380418807547663222569827671384675252890409254268390179725587513110839130130575645804687481539090113470509041345869660412 : Int) * 376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125 = (380418807547663222569827671384675252890409254268390179725587513110839130130575645804687481539090113470509041345869660412 : Int) * 376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082E0LogY ^ 2) * q11EdgeS003G006082E0LogH1)) = q11EdgeS003G006082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082E0LogY ^ 2) 0 5 q11EdgeS003G006082E0LogH1 q11EdgeS003G006082E0LogH0 q11EdgeS003G006082E0LogH1_exact hBridge32
theorem q11EdgeS003G006082E0LogP0_exact : (q11EdgeS003G006082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082E0LogP0 := by
  have hBridge1 : q11EdgeS003G006082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082E0LogP1_exact : (q11EdgeS003G006082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082E0LogP1 := by
  have hBridge1 : q11EdgeS003G006082E0LogP1 = N3.frac (6112344308002822821409) (222382349408163165640225) := rfl
  have hBridge2 : q11EdgeS003G006082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt4 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge8 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge10 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6112344308002822821409 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 1 * 222382349408163165640225 := rfl
  have hBridge15 : (q11EdgeS003G006082E0LogP0 * (q11EdgeS003G006082E0LogY ^ 2)) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6112344308002822821409 : Int) * 222382349408163165640225 = (6112344308002822821409 : Int) * 222382349408163165640225 := rfl
  have hBridge19 : (q11EdgeS003G006082E0LogP0 * (q11EdgeS003G006082E0LogY ^ 2)) = q11EdgeS003G006082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E0LogY ^ 2) 0 q11EdgeS003G006082E0LogP0 q11EdgeS003G006082E0LogP1 q11EdgeS003G006082E0LogP0_exact hBridge19
theorem q11EdgeS003G006082E0LogP2_exact : (q11EdgeS003G006082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082E0LogP2 := by
  have hBridge1 : q11EdgeS003G006082E0LogP2 = N3.frac (37360752939574506976743611348264707108745281) (49453909328294368267295818562499750034138050625) := rfl
  have hBridge2 : q11EdgeS003G006082E0LogP1 = N3.frac (6112344308002822821409) (222382349408163165640225) := rfl
  have hBridge3 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt4 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge8 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge10 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge9.trans hBridge8
  have hInt11 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49453909328294368267295818562499750034138050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6112344308002822821409 : Int) * (6112344308002822821409 : Int) * (49453909328294368267295818562499750034138050625 : Int) = (37360752939574506976743611348264707108745281 : Int) * 222382349408163165640225 * 222382349408163165640225 := rfl
  have hBridge15 : (q11EdgeS003G006082E0LogP1 * (q11EdgeS003G006082E0LogY ^ 2)) = N3.frac (37360752939574506976743611348264707108745281) (49453909328294368267295818562499750034138050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49453909328294368267295818562499750034138050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49453909328294368267295818562499750034138050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37360752939574506976743611348264707108745281 : Int) * 49453909328294368267295818562499750034138050625 = (37360752939574506976743611348264707108745281 : Int) * 49453909328294368267295818562499750034138050625 := rfl
  have hBridge19 : (q11EdgeS003G006082E0LogP1 * (q11EdgeS003G006082E0LogY ^ 2)) = q11EdgeS003G006082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E0LogY ^ 2) 1 q11EdgeS003G006082E0LogP1 q11EdgeS003G006082E0LogP2 q11EdgeS003G006082E0LogP1_exact hBridge19
theorem q11EdgeS003G006082E0LogP3_exact : (q11EdgeS003G006082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082E0LogP3 := by
  have hBridge1 : q11EdgeS003G006082E0LogP3 = N3.frac (228361785572907968394459291801574559904644212312436228670334520929) (10997676543844377963473586513168786944169563613087465380636261586390625) := rfl
  have hBridge2 : q11EdgeS003G006082E0LogP2 = N3.frac (37360752939574506976743611348264707108745281) (49453909328294368267295818562499750034138050625) := rfl
  have hBridge3 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt4 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge8 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge10 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge9.trans hBridge8
  have hInt11 : (49453909328294368267295818562499750034138050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10997676543844377963473586513168786944169563613087465380636261586390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37360752939574506976743611348264707108745281 : Int) * (6112344308002822821409 : Int) * (10997676543844377963473586513168786944169563613087465380636261586390625 : Int) = (228361785572907968394459291801574559904644212312436228670334520929 : Int) * 49453909328294368267295818562499750034138050625 * 222382349408163165640225 := rfl
  have hBridge15 : (q11EdgeS003G006082E0LogP2 * (q11EdgeS003G006082E0LogY ^ 2)) = N3.frac (228361785572907968394459291801574559904644212312436228670334520929) (10997676543844377963473586513168786944169563613087465380636261586390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10997676543844377963473586513168786944169563613087465380636261586390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10997676543844377963473586513168786944169563613087465380636261586390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (228361785572907968394459291801574559904644212312436228670334520929 : Int) * 10997676543844377963473586513168786944169563613087465380636261586390625 = (228361785572907968394459291801574559904644212312436228670334520929 : Int) * 10997676543844377963473586513168786944169563613087465380636261586390625 := rfl
  have hBridge19 : (q11EdgeS003G006082E0LogP2 * (q11EdgeS003G006082E0LogY ^ 2)) = q11EdgeS003G006082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E0LogY ^ 2) 2 q11EdgeS003G006082E0LogP2 q11EdgeS003G006082E0LogP3 q11EdgeS003G006082E0LogP2_exact hBridge19
theorem q11EdgeS003G006082E0LogP4_exact : (q11EdgeS003G006082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082E0LogP4 := by
  have hBridge1 : q11EdgeS003G006082E0LogP4 = N3.frac (1395825860211925164161029822924635901716633536740671682607149103839517862020870139768961) (2445689147851160734783862410563594620906122594319731696119645121937362385265094000475062890625) := rfl
  have hBridge2 : q11EdgeS003G006082E0LogP3 = N3.frac (228361785572907968394459291801574559904644212312436228670334520929) (10997676543844377963473586513168786944169563613087465380636261586390625) := rfl
  have hBridge3 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt4 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge8 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge10 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge9.trans hBridge8
  have hInt11 : (10997676543844377963473586513168786944169563613087465380636261586390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2445689147851160734783862410563594620906122594319731696119645121937362385265094000475062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (228361785572907968394459291801574559904644212312436228670334520929 : Int) * (6112344308002822821409 : Int) * (2445689147851160734783862410563594620906122594319731696119645121937362385265094000475062890625 : Int) = (1395825860211925164161029822924635901716633536740671682607149103839517862020870139768961 : Int) * 10997676543844377963473586513168786944169563613087465380636261586390625 * 222382349408163165640225 := rfl
  have hBridge15 : (q11EdgeS003G006082E0LogP3 * (q11EdgeS003G006082E0LogY ^ 2)) = N3.frac (1395825860211925164161029822924635901716633536740671682607149103839517862020870139768961) (2445689147851160734783862410563594620906122594319731696119645121937362385265094000475062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2445689147851160734783862410563594620906122594319731696119645121937362385265094000475062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2445689147851160734783862410563594620906122594319731696119645121937362385265094000475062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1395825860211925164161029822924635901716633536740671682607149103839517862020870139768961 : Int) * 2445689147851160734783862410563594620906122594319731696119645121937362385265094000475062890625 = (1395825860211925164161029822924635901716633536740671682607149103839517862020870139768961 : Int) * 2445689147851160734783862410563594620906122594319731696119645121937362385265094000475062890625 := rfl
  have hBridge19 : (q11EdgeS003G006082E0LogP3 * (q11EdgeS003G006082E0LogY ^ 2)) = q11EdgeS003G006082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E0LogY ^ 2) 3 q11EdgeS003G006082E0LogP3 q11EdgeS003G006082E0LogP4 q11EdgeS003G006082E0LogP3_exact hBridge19
theorem q11EdgeS003G006082E0LogP5_exact : (q11EdgeS003G006082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082E0LogP5 := by
  have hBridge1 : q11EdgeS003G006082E0LogP5 = N3.frac (8531768251629504618003078297202145761337751568435649164279509381067481462814368331145123623659336645424486049) (543878098621189651336675379270050839528032577055891523778015916250184874894459152645549565902675557590695967275390625) := rfl
  have hBridge2 : q11EdgeS003G006082E0LogP4 = N3.frac (1395825860211925164161029822924635901716633536740671682607149103839517862020870139768961) (2445689147851160734783862410563594620906122594319731696119645121937362385265094000475062890625) := rfl
  have hBridge3 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt4 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge8 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge10 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge9.trans hBridge8
  have hInt11 : (2445689147851160734783862410563594620906122594319731696119645121937362385265094000475062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (543878098621189651336675379270050839528032577055891523778015916250184874894459152645549565902675557590695967275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1395825860211925164161029822924635901716633536740671682607149103839517862020870139768961 : Int) * (6112344308002822821409 : Int) * (543878098621189651336675379270050839528032577055891523778015916250184874894459152645549565902675557590695967275390625 : Int) = (8531768251629504618003078297202145761337751568435649164279509381067481462814368331145123623659336645424486049 : Int) * 2445689147851160734783862410563594620906122594319731696119645121937362385265094000475062890625 * 222382349408163165640225 := rfl
  have hBridge15 : (q11EdgeS003G006082E0LogP4 * (q11EdgeS003G006082E0LogY ^ 2)) = N3.frac (8531768251629504618003078297202145761337751568435649164279509381067481462814368331145123623659336645424486049) (543878098621189651336675379270050839528032577055891523778015916250184874894459152645549565902675557590695967275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (543878098621189651336675379270050839528032577055891523778015916250184874894459152645549565902675557590695967275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (543878098621189651336675379270050839528032577055891523778015916250184874894459152645549565902675557590695967275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8531768251629504618003078297202145761337751568435649164279509381067481462814368331145123623659336645424486049 : Int) * 543878098621189651336675379270050839528032577055891523778015916250184874894459152645549565902675557590695967275390625 = (8531768251629504618003078297202145761337751568435649164279509381067481462814368331145123623659336645424486049 : Int) * 543878098621189651336675379270050839528032577055891523778015916250184874894459152645549565902675557590695967275390625 := rfl
  have hBridge19 : (q11EdgeS003G006082E0LogP4 * (q11EdgeS003G006082E0LogY ^ 2)) = q11EdgeS003G006082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E0LogY ^ 2) 4 q11EdgeS003G006082E0LogP4 q11EdgeS003G006082E0LogP5 q11EdgeS003G006082E0LogP4_exact hBridge19
theorem q11EdgeS003G006082E0LogP6_exact : (q11EdgeS003G006082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082E0LogP6 := by
  have hBridge1 : q11EdgeS003G006082E0LogP6 = N3.frac (52149105110046797934788156221153631425944377746701555443176119565500164440269811555437298539348448532166988779836001573111939023041) (120948889363024822294352120537114858951128270900049842958018256902619268771131583803192977097698040867612858131927196494441314760215087890625) := rfl
  have hBridge2 : q11EdgeS003G006082E0LogP5 = N3.frac (8531768251629504618003078297202145761337751568435649164279509381067481462814368331145123623659336645424486049) (543878098621189651336675379270050839528032577055891523778015916250184874894459152645549565902675557590695967275390625) := rfl
  have hBridge3 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hInt4 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge8 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge10 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge9.trans hBridge8
  have hInt11 : (543878098621189651336675379270050839528032577055891523778015916250184874894459152645549565902675557590695967275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120948889363024822294352120537114858951128270900049842958018256902619268771131583803192977097698040867612858131927196494441314760215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8531768251629504618003078297202145761337751568435649164279509381067481462814368331145123623659336645424486049 : Int) * (6112344308002822821409 : Int) * (120948889363024822294352120537114858951128270900049842958018256902619268771131583803192977097698040867612858131927196494441314760215087890625 : Int) = (52149105110046797934788156221153631425944377746701555443176119565500164440269811555437298539348448532166988779836001573111939023041 : Int) * 543878098621189651336675379270050839528032577055891523778015916250184874894459152645549565902675557590695967275390625 * 222382349408163165640225 := rfl
  have hBridge15 : (q11EdgeS003G006082E0LogP5 * (q11EdgeS003G006082E0LogY ^ 2)) = N3.frac (52149105110046797934788156221153631425944377746701555443176119565500164440269811555437298539348448532166988779836001573111939023041) (120948889363024822294352120537114858951128270900049842958018256902619268771131583803192977097698040867612858131927196494441314760215087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (120948889363024822294352120537114858951128270900049842958018256902619268771131583803192977097698040867612858131927196494441314760215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (120948889363024822294352120537114858951128270900049842958018256902619268771131583803192977097698040867612858131927196494441314760215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52149105110046797934788156221153631425944377746701555443176119565500164440269811555437298539348448532166988779836001573111939023041 : Int) * 120948889363024822294352120537114858951128270900049842958018256902619268771131583803192977097698040867612858131927196494441314760215087890625 = (52149105110046797934788156221153631425944377746701555443176119565500164440269811555437298539348448532166988779836001573111939023041 : Int) * 120948889363024822294352120537114858951128270900049842958018256902619268771131583803192977097698040867612858131927196494441314760215087890625 := rfl
  have hBridge19 : (q11EdgeS003G006082E0LogP5 * (q11EdgeS003G006082E0LogY ^ 2)) = q11EdgeS003G006082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E0LogY ^ 2) 5 q11EdgeS003G006082E0LogP5 q11EdgeS003G006082E0LogP6 q11EdgeS003G006082E0LogP5_exact hBridge19
def q11EdgeS003G006082E0LogPositive : QI := ⟨((1918401567385 : Rat) / 1099511627776), ((1918401567711 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082E0LogPositive_exact : logPos q11EdgeS003G006082E0LogArgument q11EdgeS003G006082E0LogK = q11EdgeS003G006082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082E0LogArgument q11EdgeS003G006082E0LogK q11EdgeS003G006082E0LogDown q11EdgeS003G006082E0LogUp q11EdgeS003G006082E0LogY q11EdgeS003G006082E0LogH0 q11EdgeS003G006082E0LogP6 q11EdgeS003G006082E0LogPositive
    q11EdgeS003G006082E0LogDown_exact q11EdgeS003G006082E0LogUp_exact q11EdgeS003G006082E0LogY_exact q11EdgeS003G006082E0LogH0_exact q11EdgeS003G006082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082E0LogDown = N3.frac (196696423791) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G006082E0LogUp = N3.frac (786785695165) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082E0LogY = N3.frac (-78181483153) (471574330735) := rfl
  have hBridge7 : q11EdgeS003G006082E0LogH0 = N3.frac (380418807547663222569827671384675252890409254268390179725587513110839130130575645804687481539090113470509041345869660412) (376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125) := rfl
  have hBridge8 : q11EdgeS003G006082E0LogP6 = N3.frac (52149105110046797934788156221153631425944377746701555443176119565500164440269811555437298539348448532166988779836001573111939023041) (120948889363024822294352120537114858951128270900049842958018256902619268771131583803192977097698040867612858131927196494441314760215087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (196696423791 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196696423790 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (471574330735 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 471574330734 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-78181483153 : Int) * 1 < (0 : Int) * 471574330735 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78181483152 rfl
  have hBridge16 : q11EdgeS003G006082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G006082E0LogY) = N3.frac (78181483153) (471574330735) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-78181483153) (471574330735))
  have hInt18 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-78181483153 : Int) * (380418807547663222569827671384675252890409254268390179725587513110839130130575645804687481539090113470509041345869660412 : Int) * (177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875 : Int) = (-29741706593371981479860671456474208466227545667859440176646662319302236073996774542671269466378372217243460978316289301634609039036 : Int) * 471574330735 * 376907522344484428376316037834145231792926575899732825978165029961378118301860192783365849170554161410352305321845703125 := rfl
  have hBridge22 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogH0) = N3.frac (-29741706593371981479860671456474208466227545667859440176646662319302236073996774542671269466378372217243460978316289301634609039036) (177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-29741706593371981479860671456474208466227545667859440176646662319302236073996774542671269466378372217243460978316289301634609039036 : Int) * (177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875 : Int) = (-59483413186743962959721342912948416932455091335718880353293324638604472147993549085342538932756744434486921956632578603269218078072 : Int) * 1 * 177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogH0)) = N3.frac (-59483413186743962959721342912948416932455091335718880353293324638604472147993549085342538932756744434486921956632578603269218078072) (177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (120948889363024822294352120537114858951128270900049842958018256902619268771131583803192977097698040867612858131927196494441314760215087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57036391554509991028651408412717988337702238422828780771069312200763975739261462520611294130899136331265212310644070022611001155781907076670687255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (78181483153 : Int) * (52149105110046797934788156221153631425944377746701555443176119565500164440269811555437298539348448532166988779836001573111939023041 : Int) * (57036391554509991028651408412717988337702238422828780771069312200763975739261462520611294130899136331265212310644070022611001155781907076670687255859375 : Int) = (4077094382605149943780235428228054777552241735918815758199569240622064786205683946895905881301902236514301011873488383091132558513043220328273 : Int) * 471574330735 * 120948889363024822294352120537114858951128270900049842958018256902619268771131583803192977097698040867612858131927196494441314760215087890625 := rfl
  have hBridge32 : ((-q11EdgeS003G006082E0LogY) * q11EdgeS003G006082E0LogP6) = N3.frac (4077094382605149943780235428228054777552241735918815758199569240622064786205683946895905881301902236514301011873488383091132558513043220328273) (57036391554509991028651408412717988337702238422828780771069312200763975739261462520611294130899136331265212310644070022611001155781907076670687255859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (471574330735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-78181483153 : Int) * (-78181483153 : Int) * (222382349408163165640225 : Int) = (6112344308002822821409 : Int) * 471574330735 * 471574330735 := rfl
  have hBridge37 : (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) = N3.frac (6112344308002822821409) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G006082E0LogY ^ 2) = (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogY) := pow_two q11EdgeS003G006082E0LogY
  have hBridge39 : (q11EdgeS003G006082E0LogY ^ 2) = N3.frac (6112344308002822821409) (222382349408163165640225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 222382349408163165640225 - (6112344308002822821409 : Int) * 1) * (222382349408163165640225 : Int) = (216270005100160342818816 : Int) * 1 * 222382349408163165640225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G006082E0LogY ^ 2)) = N3.frac (216270005100160342818816) (222382349408163165640225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (57036391554509991028651408412717988337702238422828780771069312200763975739261462520611294130899136331265212310644070022611001155781907076670687255859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (222382349408163165640225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (55468703902162380184667620251419958120570325742966021627692253026333219327262658633513763177236074434244939452800483378361687957949264796057600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (216270005100160342818816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4077094382605149943780235428228054777552241735918815758199569240622064786205683946895905881301902236514301011873488383091132558513043220328273 : Int) * 222382349408163165640225 * (55468703902162380184667620251419958120570325742966021627692253026333219327262658633513763177236074434244939452800483378361687957949264796057600000000000 : Int) = (4077094382605149943780235428228054777552241735918815758199569240622064786205683946895905881301902236514301011873488383091132558513043220328273 : Int) * 57036391554509991028651408412717988337702238422828780771069312200763975739261462520611294130899136331265212310644070022611001155781907076670687255859375 * (216270005100160342818816 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G006082E0LogY) * q11EdgeS003G006082E0LogP6) / ((1 : Rat) - (q11EdgeS003G006082E0LogY ^ 2))) = N3.frac (4077094382605149943780235428228054777552241735918815758199569240622064786205683946895905881301902236514301011873488383091132558513043220328273) (55468703902162380184667620251419958120570325742966021627692253026333219327262658633513763177236074434244939452800483378361687957949264796057600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (55468703902162380184667620251419958120570325742966021627692253026333219327262658633513763177236074434244939452800483378361687957949264796057600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (27734351951081190092333810125709979060285162871483010813846126513166609663631329316756881588618037217122469726400241689180843978974632398028800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4077094382605149943780235428228054777552241735918815758199569240622064786205683946895905881301902236514301011873488383091132558513043220328273 : Int) * (27734351951081190092333810125709979060285162871483010813846126513166609663631329316756881588618037217122469726400241689180843978974632398028800000000000 : Int) = (4077094382605149943780235428228054777552241735918815758199569240622064786205683946895905881301902236514301011873488383091132558513043220328273 : Int) * 1 * 55468703902162380184667620251419958120570325742966021627692253026333219327262658633513763177236074434244939452800483378361687957949264796057600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G006082E0LogY) * q11EdgeS003G006082E0LogP6) / ((1 : Rat) - (q11EdgeS003G006082E0LogY ^ 2)))) = N3.frac (4077094382605149943780235428228054777552241735918815758199569240622064786205683946895905881301902236514301011873488383091132558513043220328273) (27734351951081190092333810125709979060285162871483010813846126513166609663631329316756881588618037217122469726400241689180843978974632398028800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G006082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G006082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G006082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G006082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((786785695165 : Int) * 274877906944 - (196696423791 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G006082E0LogUp - q11EdgeS003G006082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (786785695164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (196696423791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (786785695164 : Int) = (1 : Int) * 1099511627776 * (196696423791 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G006082E0LogUp - q11EdgeS003G006082E0LogDown) / q11EdgeS003G006082E0LogDown) = N3.frac (1) (786785695164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (27734351951081190092333810125709979060285162871483010813846126513166609663631329316756881588618037217122469726400241689180843978974632398028800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (61015574292378618203134382276561953932627358317262623790461478328966541259988924496865139494959681877669433398080531716197856753744191275663360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-59483413186743962959721342912948416932455091335718880353293324638604472147993549085342538932756744434486921956632578603269218078072 : Int) * 27734351951081190092333810125709979060285162871483010813846126513166609663631329316756881588618037217122469726400241689180843978974632398028800000000000 - (4077094382605149943780235428228054777552241735918815758199569240622064786205683946895905881301902236514301011873488383091132558513043220328273 : Int) * 177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875) * (61015574292378618203134382276561953932627358317262623790461478328966541259988924496865139494959681877669433398080531716197856753744191275663360000000000 : Int) = (-20419806474480816943058798572805463022120019006445793310121612168433565570560293070939559093033179537510654234814780807493735617686381331501333640973951 : Int) * 177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875 * 27734351951081190092333810125709979060285162871483010813846126513166609663631329316756881588618037217122469726400241689180843978974632398028800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082E0LogY) * q11EdgeS003G006082E0LogP6) / ((1 : Rat) - (q11EdgeS003G006082E0LogY ^ 2))))) = N3.frac (-20419806474480816943058798572805463022120019006445793310121612168433565570560293070939559093033179537510654234814780807493735617686381331501333640973951) (61015574292378618203134382276561953932627358317262623790461478328966541259988924496865139494959681877669433398080531716197856753744191275663360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G006082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (61015574292378618203134382276561953932627358317262623790461478328966541259988924496865139494959681877669433398080531716197856753744191275663360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2979276088495049716949921009597751656866570230335089052268626871531569397460396703948493139402328216683077802640650962704973474303915589632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-20419806474480816943058798572805463022120019006445793310121612168433565570560293070939559093033179537510654234814780807493735617686381331501333640973951 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 61015574292378618203134382276561953932627358317262623790461478328966541259988924496865139494959681877669433398080531716197856753744191275663360000000000) * (2979276088495049716949921009597751656866570230335089052268626871531569397460396703948493139402328216683077802640650962704973474303915589632000000000000000000000 : Int) = (5198169599538258839626205210904502104403984555872069534341459308155610310741301105798818254826719156600515747275963300256318836530747721343811097185239510321757 : Int) * 61015574292378618203134382276561953932627358317262623790461478328966541259988924496865139494959681877669433398080531716197856753744191275663360000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082E0LogY) * q11EdgeS003G006082E0LogP6) / ((1 : Rat) - (q11EdgeS003G006082E0LogY ^ 2))))) + ((q11EdgeS003G006082E0LogK : Rat) * L2.lo)) = N3.frac (5198169599538258839626205210904502104403984555872069534341459308155610310741301105798818254826719156600515747275963300256318836530747721343811097185239510321757) (2979276088495049716949921009597751656866570230335089052268626871531569397460396703948493139402328216683077802640650962704973474303915589632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (27734351951081190092333810125709979060285162871483010813846126513166609663631329316756881588618037217122469726400241689180843978974632398028800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (305077871461893091015671911382809769663136791586313118952307391644832706299944622484325697474798409388347166990402658580989283768720956378316800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-59483413186743962959721342912948416932455091335718880353293324638604472147993549085342538932756744434486921956632578603269218078072 : Int) * 27734351951081190092333810125709979060285162871483010813846126513166609663631329316756881588618037217122469726400241689180843978974632398028800000000000 + (4077094382605149943780235428228054777552241735918815758199569240622064786205683946895905881301902236514301011873488383091132558513043220328273 : Int) * 177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875) * (305077871461893091015671911382809769663136791586313118952307391644832706299944622484325697474798409388347166990402658580989283768720956378316800000000000 : Int) = (-102099032282708008297980694100862135689582889926079648360394114161777304559116040058172748633455968298911421970759281776251933660426990370219717357647749 : Int) * 177739912598587302430190278266483976613540794136911687875963395727418109036473375117353827163259033536156052082713766226107373046875 * 27734351951081190092333810125709979060285162871483010813846126513166609663631329316756881588618037217122469726400241689180843978974632398028800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082E0LogY) * q11EdgeS003G006082E0LogP6) / ((1 : Rat) - (q11EdgeS003G006082E0LogY ^ 2))))) = N3.frac (-102099032282708008297980694100862135689582889926079648360394114161777304559116040058172748633455968298911421970759281776251933660426990370219717357647749) (305077871461893091015671911382809769663136791586313118952307391644832706299944622484325697474798409388347166990402658580989283768720956378316800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (305077871461893091015671911382809769663136791586313118952307391644832706299944622484325697474798409388347166990402658580989283768720956378316800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (786785695164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3766393474838186308835455696084071230409096192423618752497622119072008719752402746720070339195042091214162555437069859024559058873098226892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-102099032282708008297980694100862135689582889926079648360394114161777304559116040058172748633455968298911421970759281776251933660426990370219717357647749 : Int) * 786785695164 + (1 : Int) * 305077871461893091015671911382809769663136791586313118952307391644832706299944622484325697474798409388347166990402658580989283768720956378316800000000000) * (3766393474838186308835455696084071230409096192423618752497622119072008719752402746720070339195042091214162555437069859024559058873098226892800000000000 : Int) = (-1260481880028645137212429774932918211691347842693356041029643789207174733994073051652425843024496415371382970037188969749548209797189209689981695773429 : Int) * 305077871461893091015671911382809769663136791586313118952307391644832706299944622484325697474798409388347166990402658580989283768720956378316800000000000 * 786785695164 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082E0LogY) * q11EdgeS003G006082E0LogP6) / ((1 : Rat) - (q11EdgeS003G006082E0LogY ^ 2))))) + ((q11EdgeS003G006082E0LogUp - q11EdgeS003G006082E0LogDown) / q11EdgeS003G006082E0LogDown)) = N3.frac (-1260481880028645137212429774932918211691347842693356041029643789207174733994073051652425843024496415371382970037188969749548209797189209689981695773429) (3766393474838186308835455696084071230409096192423618752497622119072008719752402746720070339195042091214162555437069859024559058873098226892800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G006082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3766393474838186308835455696084071230409096192423618752497622119072008719752402746720070339195042091214162555437069859024559058873098226892800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (36781186277716663172221247032071008109463830004136901879859591006562585153832058073438186906201582922013306205440135342036709559307599872000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1260481880028645137212429774932918211691347842693356041029643789207174733994073051652425843024496415371382970037188969749548209797189209689981695773429 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3766393474838186308835455696084071230409096192423618752497622119072008719752402746720070339195042091214162555437069859024559058873098226892800000000000) * (36781186277716663172221247032071008109463830004136901879859591006562585153832058073438186906201582922013306205440135342036709559307599872000000000000000000000 : Int) = (64174933338493626275526358543772621856628080877401075044941377006929990062698652534189910010770828938297772016606943800897878503156268725160032678710539005363 : Int) * 3766393474838186308835455696084071230409096192423618752497622119072008719752402746720070339195042091214162555437069859024559058873098226892800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082E0LogY) * q11EdgeS003G006082E0LogP6) / ((1 : Rat) - (q11EdgeS003G006082E0LogY ^ 2))))) + ((q11EdgeS003G006082E0LogUp - q11EdgeS003G006082E0LogDown) / q11EdgeS003G006082E0LogDown)) + ((q11EdgeS003G006082E0LogK : Rat) * L2.hi)) = N3.frac (64174933338493626275526358543772621856628080877401075044941377006929990062698652534189910010770828938297772016606943800897878503156268725160032678710539005363) (36781186277716663172221247032071008109463830004136901879859591006562585153832058073438186906201582922013306205440135342036709559307599872000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2979276088495049716949921009597751656866570230335089052268626871531569397460396703948493139402328216683077802640650962704973474303915589632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1918401567385 : Int) * 2979276088495049716949921009597751656866570230335089052268626871531569397460396703948493139402328216683077802640650962704973474303915589632000000000000000000000 ≤ (5198169599538258839626205210904502104403984555872069534341459308155610310741301105798818254826719156600515747275963300256318836530747721343811097185239510321757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2473691936000756463154087195233529643248281281948275705550117472972080750330395203363795688406561456788947373331869544092190776371342257275225794304192578322432 rfl
  have hInt115 : (5198169599538258839626205210904502104403984555872069534341459308155610310741301105798818254826719156600515747275963300256318836530747721343811097185239510321757 : Int) * 1099511627776 < ((1918401567385 : Int)+1) * 2979276088495049716949921009597751656866570230335089052268626871531569397460396703948493139402328216683077802640650962704973474303915589632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505584152494293253795833814364222013618288948386813346718509398559488647130001500584697450995766759894130429308781418612782697932573332356774205695807421677567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082E0LogY) * q11EdgeS003G006082E0LogP6) / ((1 : Rat) - (q11EdgeS003G006082E0LogY ^ 2))))) + ((q11EdgeS003G006082E0LogK : Rat) * L2.lo))) = N3.frac (1918401567385) 1099511627776 := root129_rdn_cert (1918401567385 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (36781186277716663172221247032071008109463830004136901879859591006562585153832058073438186906201582922013306205440135342036709559307599872000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1918401567711 : Int)-1) * 36781186277716663172221247032071008109463830004136901879859591006562585153832058073438186906201582922013306205440135342036709559307599872000000000000000000000 < (64174933338493626275526358543772621856628080877401075044941377006929990062698652534189910010770828938297772016606943800897878503156268725160032678710539005363 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18230957225728724361033800368921732665065963290740325715411948967508025089395378820480419570739882577015912191978160404784563136992563546378362513012123762687 rfl
  have hInt119 : (64174933338493626275526358543772621856628080877401075044941377006929990062698652534189910010770828938297772016606943800897878503156268725160032678710539005363 : Int) * 1099511627776 ≤ (1918401567711 : Int) * 36781186277716663172221247032071008109463830004136901879859591006562585153832058073438186906201582922013306205440135342036709559307599872000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18550229051987938811187446663149275444397866713396576164447642039054560064436679252957767335461700344997394013461974937252146422315036325621637486987876237312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082E0LogY) * q11EdgeS003G006082E0LogP6) / ((1 : Rat) - (q11EdgeS003G006082E0LogY ^ 2))))) + ((q11EdgeS003G006082E0LogUp - q11EdgeS003G006082E0LogDown) / q11EdgeS003G006082E0LogDown)) + ((q11EdgeS003G006082E0LogK : Rat) * L2.hi))) = N3.frac (1918401567711) 1099511627776 := root129_rup_cert (1918401567711 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G006082E0LogPositive.lo = N3.frac (1918401567385) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G006082E0LogPositive.hi = N3.frac (1918401567711) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1918401567385 : Int) * 1099511627776 = (1918401567385 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G006082E0LogY) * q11EdgeS003G006082E0LogP6) / ((1 : Rat) - (q11EdgeS003G006082E0LogY ^ 2))))) + ((q11EdgeS003G006082E0LogK : Rat) * L2.lo))) = q11EdgeS003G006082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1918401567711 : Int) * 1099511627776 = (1918401567711 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G006082E0LogY * q11EdgeS003G006082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G006082E0LogY) * q11EdgeS003G006082E0LogP6) / ((1 : Rat) - (q11EdgeS003G006082E0LogY ^ 2))))) + ((q11EdgeS003G006082E0LogUp - q11EdgeS003G006082E0LogDown) / q11EdgeS003G006082E0LogDown)) + ((q11EdgeS003G006082E0LogK : Rat) * L2.hi))) = q11EdgeS003G006082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G006082E0LogValue : QI := ⟨((1918401567385 : Rat) / 1099511627776), ((1918401567711 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G006082E0LogValue_exact : logI q11EdgeS003G006082E0LogArgument = q11EdgeS003G006082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082E0LogArgument q11EdgeS003G006082E0LogK q11EdgeS003G006082E0LogPositive q11EdgeS003G006082E0LogValue q11EdgeS003G006082E0LogK_exact q11EdgeS003G006082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082E0LogArgument = N3.frac (145839824060889958162847471979480915742011041) (25475898858682115980209165386272176025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt7 : (0 : Int) * 25475898858682115980209165386272176025000000 < (145839824060889958162847471979480915742011041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145839824060889958162847471979480915742011040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082E0LogPositive.lo = N3.frac (1918401567385) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G006082E0LogPositive.hi = N3.frac (1918401567711) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G006082E0LogValue.lo = N3.frac (1918401567385) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G006082E0LogValue.hi = N3.frac (1918401567711) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1918401567385 : Int) * 1099511627776 = (1918401567385 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G006082E0LogPositive.lo = q11EdgeS003G006082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1918401567711 : Int) * 1099511627776 = (1918401567711 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G006082E0LogPositive.hi = q11EdgeS003G006082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082E0AtanMagnitude : Rat := ((12024885696423143006929 : Rat) / 1114427229050000000000)
def q11EdgeS003G006082E0AtanReduced : Rat := ((1114427229050000000000 : Rat) / 12024885696423143006929)
def q11EdgeS003G006082E0AtanRatio : Rat := ((1114427229050000000000 : Rat) / 12024885696423143006929)
def q11EdgeS003G006082E0AtanDown : Rat := ((101899155433 : Rat) / 1099511627776)
def q11EdgeS003G006082E0AtanUp : Rat := ((50949577717 : Rat) / 549755813888)
def q11EdgeS003G006082E0AtanIndex : Nat := 0
theorem q11EdgeS003G006082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082E0AtanArgument = q11EdgeS003G006082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082E0AtanArgument = N3.frac (12024885696423143006929) (1114427229050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (0 : Int) * 1114427229050000000000 ≤ (12024885696423143006929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12024885696423143006929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082E0AtanMagnitude = N3.frac (12024885696423143006929) (1114427229050000000000) := rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12024885696423143006929 : Int) * 1114427229050000000000 = (12024885696423143006929 : Int) * 1114427229050000000000 := rfl
  have hBridge11 : q11EdgeS003G006082E0AtanArgument = q11EdgeS003G006082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082E0AtanMagnitude = q11EdgeS003G006082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G006082E0AtanMagnitude = N3.frac (12024885696423143006929) (1114427229050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (1 : Int) * 1114427229050000000000 < (12024885696423143006929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10910458467373143006928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12024885696423143006929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12024885696423143006929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1114427229050000000000 * (12024885696423143006929 : Int) = (1114427229050000000000 : Int) * 1 * (12024885696423143006929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082E0AtanMagnitude) = N3.frac (1114427229050000000000) (12024885696423143006929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082E0AtanReduced = N3.frac (1114427229050000000000) (12024885696423143006929) := rfl
  have hInt14 : (12024885696423143006929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12024885696423143006929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114427229050000000000 : Int) * 12024885696423143006929 = (1114427229050000000000 : Int) * 12024885696423143006929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082E0AtanMagnitude) = q11EdgeS003G006082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082E0AtanIndex_exact : atIdx q11EdgeS003G006082E0AtanReduced = q11EdgeS003G006082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G006082E0AtanReduced = N3.frac (1114427229050000000000) (12024885696423143006929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12024885696423143006929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12024885696423143006928 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1114427229050000000000 : Int) * 8 < (1 : Int) * 12024885696423143006929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3109467864023143006928 rfl
  have hBridge13 : q11EdgeS003G006082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G006082E0AtanIndex]
theorem q11EdgeS003G006082E0AtanRatio_exact : (q11EdgeS003G006082E0AtanReduced - (q11EdgeS003G006082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082E0AtanReduced * ((q11EdgeS003G006082E0AtanIndex : Rat) / 4)) = q11EdgeS003G006082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G006082E0AtanReduced = N3.frac (1114427229050000000000) (12024885696423143006929) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G006082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G006082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G006082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12024885696423143006929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12024885696423143006929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1114427229050000000000 : Int) * 1 - (0 : Int) * 12024885696423143006929) * (12024885696423143006929 : Int) = (1114427229050000000000 : Int) * 12024885696423143006929 * 1 := rfl
  have hBridge16 : (q11EdgeS003G006082E0AtanReduced - ((q11EdgeS003G006082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1114427229050000000000) (12024885696423143006929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12024885696423143006929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114427229050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12024885696423143006929 * 1 := rfl
  have hBridge22 : (q11EdgeS003G006082E0AtanReduced * ((q11EdgeS003G006082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082E0AtanReduced * ((q11EdgeS003G006082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12024885696423143006929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12024885696423143006929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1114427229050000000000 : Int) * 1 * (12024885696423143006929 : Int) = (1114427229050000000000 : Int) * 12024885696423143006929 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082E0AtanReduced - ((q11EdgeS003G006082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082E0AtanReduced * ((q11EdgeS003G006082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1114427229050000000000) (12024885696423143006929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082E0AtanRatio = N3.frac (1114427229050000000000) (12024885696423143006929) := rfl
  have hInt35 : (12024885696423143006929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12024885696423143006929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1114427229050000000000 : Int) * 12024885696423143006929 = (1114427229050000000000 : Int) * 12024885696423143006929 := rfl
  have hBridge38 : ((q11EdgeS003G006082E0AtanReduced - ((q11EdgeS003G006082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082E0AtanReduced * ((q11EdgeS003G006082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082E0AtanDown_exact : rdn q11EdgeS003G006082E0AtanRatio = q11EdgeS003G006082E0AtanDown := by
  have hBridge1 : q11EdgeS003G006082E0AtanRatio = N3.frac (1114427229050000000000) (12024885696423143006929) := rfl
  have hInt2 : 0 < (12024885696423143006929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (101899155433 : Int) * 12024885696423143006929 ≤ (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6782392691354833004743 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 < ((101899155433 : Int)+1) * 12024885696423143006929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5242493005068310002185 rfl
  have hBridge5 : (rdn q11EdgeS003G006082E0AtanRatio) = N3.frac (101899155433) 1099511627776 := root129_rdn_cert (101899155433 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101899155433 : Int) * 1099511627776 = (101899155433 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082E0AtanRatio) = q11EdgeS003G006082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082E0AtanUp_exact : rup q11EdgeS003G006082E0AtanRatio = q11EdgeS003G006082E0AtanUp := by
  have hBridge1 : q11EdgeS003G006082E0AtanRatio = N3.frac (1114427229050000000000) (12024885696423143006929) := rfl
  have hInt2 : 0 < (12024885696423143006929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((101899155434 : Int)-1) * 12024885696423143006929 < (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6782392691354833004742 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 ≤ (101899155434 : Int) * 12024885696423143006929 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5242493005068310002186 rfl
  have hBridge5 : (rup q11EdgeS003G006082E0AtanRatio) = N3.frac (101899155434) 1099511627776 := root129_rup_cert (101899155434 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082E0AtanUp = N3.frac (50949577717) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (101899155434 : Int) * 549755813888 = (50949577717 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082E0AtanRatio) = q11EdgeS003G006082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082E0AtanH0 : Rat := ((8922010418947142114571025078238732021547464146488055291008024157007218072135630322838976468778346053768790570987895604318293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G006082E0AtanH1 : Rat := ((2454428766612546073644483342866772620821232510073905688702055220228124706383883838956379595683465723 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G006082E0AtanH2 : Rat := ((1216963015970705276366536866116469961532982802194637036855264322811566149813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G006082E0AtanH3 : Rat := ((143728888416714593274928794558649608656405186028319 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G006082E0AtanH4 : Rat := ((13204733074859292681010535 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G006082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082E0AtanP1 : Rat := ((10383437877958693417489 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G006082E0AtanP2 : Rat := ((107815782165427334217090806730442738051065121 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G006082E0AtanP3 : Rat := ((1119498476378241542664301931138043426994870888541186157247979301169 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G006082E0AtanP4 : Rat := ((11624242883942878832948209091480156852174699864849803669086614124291989601690242582744641 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G006082E0AtanP5 : Rat := ((120699603863724288314585377571214977160025119803829355928703247797063967995841912578740682530604050741690426449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G006082E0AtanP6 : Rat := ((1253276838613204237288216647622864062300910216169990105736431633173221094738641559792495353261001193904079515235887168874265604766561 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G006082E0AtanH6_exact : hsum (-q11EdgeS003G006082E0AtanDown ^ 2) 6 0 = q11EdgeS003G006082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101899155433 : Int) * (101899155433 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0AtanDown ^ 2) = (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) := pow_two q11EdgeS003G006082E0AtanDown
  have hBridge8 : (q11EdgeS003G006082E0AtanDown ^ 2) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E0AtanDown ^ 2)) = N3.frac (-10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082E0AtanH5_exact : hsum (-q11EdgeS003G006082E0AtanDown ^ 2) 5 1 = q11EdgeS003G006082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101899155433 : Int) * (101899155433 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0AtanDown ^ 2) = (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) := pow_two q11EdgeS003G006082E0AtanDown
  have hBridge8 : (q11EdgeS003G006082E0AtanDown ^ 2) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E0AtanDown ^ 2)) = N3.frac (-10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10383437877958693417489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH6)) = q11EdgeS003G006082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082E0AtanDown ^ 2) 5 0 q11EdgeS003G006082E0AtanH6 q11EdgeS003G006082E0AtanH5 q11EdgeS003G006082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_33fe31981aefd4cb : q11EdgeS003G006082E0AtanH4 = N3.frac (13204733074859292681010535) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanH4_exact : hsum (-q11EdgeS003G006082E0AtanDown ^ 2) 4 2 = q11EdgeS003G006082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101899155433 : Int) * (101899155433 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0AtanDown ^ 2) = (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) := pow_two q11EdgeS003G006082E0AtanDown
  have hBridge8 : (q11EdgeS003G006082E0AtanDown ^ 2) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E0AtanDown ^ 2)) = N3.frac (-10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E0AtanH4 = N3.frac (13204733074859292681010535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33fe31981aefd4cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10383437877958693417489 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10383437877958693417489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH5) = N3.frac (-10383437877958693417489) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10383437877958693417489 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13204733074859292681010535 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH5)) = N3.frac (13204733074859292681010535) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13204733074859292681010535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13204733074859292681010535 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH5)) = q11EdgeS003G006082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082E0AtanDown ^ 2) 4 1 q11EdgeS003G006082E0AtanH5 q11EdgeS003G006082E0AtanH4 q11EdgeS003G006082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1623498ee07229be : q11EdgeS003G006082E0AtanH3 = N3.frac (143728888416714593274928794558649608656405186028319) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanH3_exact : hsum (-q11EdgeS003G006082E0AtanDown ^ 2) 3 3 = q11EdgeS003G006082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101899155433 : Int) * (101899155433 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0AtanDown ^ 2) = (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) := pow_two q11EdgeS003G006082E0AtanDown
  have hBridge8 : (q11EdgeS003G006082E0AtanDown ^ 2) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E0AtanDown ^ 2)) = N3.frac (-10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E0AtanH3 = N3.frac (143728888416714593274928794558649608656405186028319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1623498ee07229be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082E0AtanH4 = N3.frac (13204733074859292681010535) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_33fe31981aefd4cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10383437877958693417489 : Int) * (13204733074859292681010535 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-137110525577827946748000554323201469933162246615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH4) = N3.frac (-137110525577827946748000554323201469933162246615) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-137110525577827946748000554323201469933162246615 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143728888416714593274928794558649608656405186028319 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH4)) = N3.frac (143728888416714593274928794558649608656405186028319) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143728888416714593274928794558649608656405186028319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143728888416714593274928794558649608656405186028319 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH4)) = q11EdgeS003G006082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082E0AtanDown ^ 2) 3 2 q11EdgeS003G006082E0AtanH4 q11EdgeS003G006082E0AtanH3 q11EdgeS003G006082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_53668e24eb3b3451 : q11EdgeS003G006082E0AtanH2 = N3.frac (1216963015970705276366536866116469961532982802194637036855264322811566149813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanH2_exact : hsum (-q11EdgeS003G006082E0AtanDown ^ 2) 2 4 = q11EdgeS003G006082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101899155433 : Int) * (101899155433 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0AtanDown ^ 2) = (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) := pow_two q11EdgeS003G006082E0AtanDown
  have hBridge8 : (q11EdgeS003G006082E0AtanDown ^ 2) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E0AtanDown ^ 2)) = N3.frac (-10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E0AtanH2 = N3.frac (1216963015970705276366536866116469961532982802194637036855264322811566149813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53668e24eb3b3451
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082E0AtanH3 = N3.frac (143728888416714593274928794558649608656405186028319) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1623498ee07229be
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10383437877958693417489 : Int) * (143728888416714593274928794558649608656405186028319 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1492399984143012806937660379674513987092707668033380224601754936843870991 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH3) = N3.frac (-1492399984143012806937660379674513987092707668033380224601754936843870991) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1492399984143012806937660379674513987092707668033380224601754936843870991 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216963015970705276366536866116469961532982802194637036855264322811566149813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH3)) = N3.frac (1216963015970705276366536866116469961532982802194637036855264322811566149813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216963015970705276366536866116469961532982802194637036855264322811566149813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216963015970705276366536866116469961532982802194637036855264322811566149813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH3)) = q11EdgeS003G006082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082E0AtanDown ^ 2) 2 3 q11EdgeS003G006082E0AtanH3 q11EdgeS003G006082E0AtanH2 q11EdgeS003G006082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e5c1b913c52db301 : q11EdgeS003G006082E0AtanH1 = N3.frac (2454428766612546073644483342866772620821232510073905688702055220228124706383883838956379595683465723) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanH1_exact : hsum (-q11EdgeS003G006082E0AtanDown ^ 2) 1 5 = q11EdgeS003G006082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101899155433 : Int) * (101899155433 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0AtanDown ^ 2) = (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) := pow_two q11EdgeS003G006082E0AtanDown
  have hBridge8 : (q11EdgeS003G006082E0AtanDown ^ 2) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E0AtanDown ^ 2)) = N3.frac (-10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E0AtanH1 = N3.frac (2454428766612546073644483342866772620821232510073905688702055220228124706383883838956379595683465723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5c1b913c52db301
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082E0AtanH2 = N3.frac (1216963015970705276366536866116469961532982802194637036855264322811566149813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_53668e24eb3b3451
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10383437877958693417489 : Int) * (1216963015970705276366536866116469961532982802194637036855264322811566149813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12636259876105071521766727759060071544891213248028260586777836806539076892755996320141614728279557 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH2) = N3.frac (-12636259876105071521766727759060071544891213248028260586777836806539076892755996320141614728279557) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12636259876105071521766727759060071544891213248028260586777836806539076892755996320141614728279557 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454428766612546073644483342866772620821232510073905688702055220228124706383883838956379595683465723 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH2)) = N3.frac (2454428766612546073644483342866772620821232510073905688702055220228124706383883838956379595683465723) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454428766612546073644483342866772620821232510073905688702055220228124706383883838956379595683465723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454428766612546073644483342866772620821232510073905688702055220228124706383883838956379595683465723 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH2)) = q11EdgeS003G006082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082E0AtanDown ^ 2) 1 4 q11EdgeS003G006082E0AtanH2 q11EdgeS003G006082E0AtanH1 q11EdgeS003G006082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8fee7f5578a7dc74 : q11EdgeS003G006082E0AtanH0 = N3.frac (8922010418947142114571025078238732021547464146488055291008024157007218072135630322838976468778346053768790570987895604318293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanH0_exact : hsum (-q11EdgeS003G006082E0AtanDown ^ 2) 0 6 = q11EdgeS003G006082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (101899155433 : Int) * (101899155433 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082E0AtanDown ^ 2) = (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) := pow_two q11EdgeS003G006082E0AtanDown
  have hBridge8 : (q11EdgeS003G006082E0AtanDown ^ 2) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082E0AtanDown ^ 2)) = N3.frac (-10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082E0AtanH0 = N3.frac (8922010418947142114571025078238732021547464146488055291008024157007218072135630322838976468778346053768790570987895604318293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fee7f5578a7dc74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082E0AtanH1 = N3.frac (2454428766612546073644483342866772620821232510073905688702055220228124706383883838956379595683465723) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e5c1b913c52db301
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10383437877958693417489 : Int) * (2454428766612546073644483342866772620821232510073905688702055220228124706383883838956379595683465723 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25485408623996148586734852751704123004966425665204180950210513406125938152724416552744680337331532156613919897674460229547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH1) = N3.frac (-25485408623996148586734852751704123004966425665204180950210513406125938152724416552744680337331532156613919897674460229547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25485408623996148586734852751704123004966425665204180950210513406125938152724416552744680337331532156613919897674460229547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8922010418947142114571025078238732021547464146488055291008024157007218072135630322838976468778346053768790570987895604318293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH1)) = N3.frac (8922010418947142114571025078238732021547464146488055291008024157007218072135630322838976468778346053768790570987895604318293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8922010418947142114571025078238732021547464146488055291008024157007218072135630322838976468778346053768790570987895604318293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8922010418947142114571025078238732021547464146488055291008024157007218072135630322838976468778346053768790570987895604318293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082E0AtanDown ^ 2)) * q11EdgeS003G006082E0AtanH1)) = q11EdgeS003G006082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082E0AtanDown ^ 2) 0 5 q11EdgeS003G006082E0AtanH1 q11EdgeS003G006082E0AtanH0 q11EdgeS003G006082E0AtanH1_exact hBridge33
theorem q11EdgeS003G006082E0AtanP0_exact : (q11EdgeS003G006082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G006082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_db86e3977e062687 : q11EdgeS003G006082E0AtanP1 = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanP1_exact : (q11EdgeS003G006082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G006082E0AtanP1 = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db86e3977e062687
  have hBridge2 : q11EdgeS003G006082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101899155433 : Int) * (101899155433 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E0AtanDown ^ 2) = (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) := pow_two q11EdgeS003G006082E0AtanDown
  have hBridge10 : (q11EdgeS003G006082E0AtanDown ^ 2) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10383437877958693417489 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E0AtanP0 * (q11EdgeS003G006082E0AtanDown ^ 2)) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10383437877958693417489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10383437877958693417489 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082E0AtanP0 * (q11EdgeS003G006082E0AtanDown ^ 2)) = q11EdgeS003G006082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E0AtanDown ^ 2) 0 q11EdgeS003G006082E0AtanP0 q11EdgeS003G006082E0AtanP1 q11EdgeS003G006082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a9710c35d18b0633 : q11EdgeS003G006082E0AtanP2 = N3.frac (107815782165427334217090806730442738051065121) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanP2_exact : (q11EdgeS003G006082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G006082E0AtanP2 = N3.frac (107815782165427334217090806730442738051065121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9710c35d18b0633
  have hBridge2 : q11EdgeS003G006082E0AtanP1 = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db86e3977e062687
  have hBridge3 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101899155433 : Int) * (101899155433 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E0AtanDown ^ 2) = (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) := pow_two q11EdgeS003G006082E0AtanDown
  have hBridge10 : (q11EdgeS003G006082E0AtanDown ^ 2) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10383437877958693417489 : Int) * (10383437877958693417489 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (107815782165427334217090806730442738051065121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E0AtanP1 * (q11EdgeS003G006082E0AtanDown ^ 2)) = N3.frac (107815782165427334217090806730442738051065121) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (107815782165427334217090806730442738051065121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (107815782165427334217090806730442738051065121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082E0AtanP1 * (q11EdgeS003G006082E0AtanDown ^ 2)) = q11EdgeS003G006082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E0AtanDown ^ 2) 1 q11EdgeS003G006082E0AtanP1 q11EdgeS003G006082E0AtanP2 q11EdgeS003G006082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7c73e2e80a70fb6e : q11EdgeS003G006082E0AtanP3 = N3.frac (1119498476378241542664301931138043426994870888541186157247979301169) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanP3_exact : (q11EdgeS003G006082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G006082E0AtanP3 = N3.frac (1119498476378241542664301931138043426994870888541186157247979301169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c73e2e80a70fb6e
  have hBridge2 : q11EdgeS003G006082E0AtanP2 = N3.frac (107815782165427334217090806730442738051065121) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9710c35d18b0633
  have hBridge3 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101899155433 : Int) * (101899155433 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E0AtanDown ^ 2) = (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) := pow_two q11EdgeS003G006082E0AtanDown
  have hBridge10 : (q11EdgeS003G006082E0AtanDown ^ 2) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (107815782165427334217090806730442738051065121 : Int) * (10383437877958693417489 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1119498476378241542664301931138043426994870888541186157247979301169 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E0AtanP2 * (q11EdgeS003G006082E0AtanDown ^ 2)) = N3.frac (1119498476378241542664301931138043426994870888541186157247979301169) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1119498476378241542664301931138043426994870888541186157247979301169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1119498476378241542664301931138043426994870888541186157247979301169 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082E0AtanP2 * (q11EdgeS003G006082E0AtanDown ^ 2)) = q11EdgeS003G006082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E0AtanDown ^ 2) 2 q11EdgeS003G006082E0AtanP2 q11EdgeS003G006082E0AtanP3 q11EdgeS003G006082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_475d2ef03d0cb644 : q11EdgeS003G006082E0AtanP4 = N3.frac (11624242883942878832948209091480156852174699864849803669086614124291989601690242582744641) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanP4_exact : (q11EdgeS003G006082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G006082E0AtanP4 = N3.frac (11624242883942878832948209091480156852174699864849803669086614124291989601690242582744641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_475d2ef03d0cb644
  have hBridge2 : q11EdgeS003G006082E0AtanP3 = N3.frac (1119498476378241542664301931138043426994870888541186157247979301169) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7c73e2e80a70fb6e
  have hBridge3 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101899155433 : Int) * (101899155433 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E0AtanDown ^ 2) = (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) := pow_two q11EdgeS003G006082E0AtanDown
  have hBridge10 : (q11EdgeS003G006082E0AtanDown ^ 2) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1119498476378241542664301931138043426994870888541186157247979301169 : Int) * (10383437877958693417489 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11624242883942878832948209091480156852174699864849803669086614124291989601690242582744641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E0AtanP3 * (q11EdgeS003G006082E0AtanDown ^ 2)) = N3.frac (11624242883942878832948209091480156852174699864849803669086614124291989601690242582744641) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11624242883942878832948209091480156852174699864849803669086614124291989601690242582744641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11624242883942878832948209091480156852174699864849803669086614124291989601690242582744641 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082E0AtanP3 * (q11EdgeS003G006082E0AtanDown ^ 2)) = q11EdgeS003G006082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E0AtanDown ^ 2) 3 q11EdgeS003G006082E0AtanP3 q11EdgeS003G006082E0AtanP4 q11EdgeS003G006082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b8e3ddb6e7c9c129 : q11EdgeS003G006082E0AtanP5 = N3.frac (120699603863724288314585377571214977160025119803829355928703247797063967995841912578740682530604050741690426449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanP5_exact : (q11EdgeS003G006082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G006082E0AtanP5 = N3.frac (120699603863724288314585377571214977160025119803829355928703247797063967995841912578740682530604050741690426449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8e3ddb6e7c9c129
  have hBridge2 : q11EdgeS003G006082E0AtanP4 = N3.frac (11624242883942878832948209091480156852174699864849803669086614124291989601690242582744641) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_475d2ef03d0cb644
  have hBridge3 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101899155433 : Int) * (101899155433 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E0AtanDown ^ 2) = (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) := pow_two q11EdgeS003G006082E0AtanDown
  have hBridge10 : (q11EdgeS003G006082E0AtanDown ^ 2) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11624242883942878832948209091480156852174699864849803669086614124291989601690242582744641 : Int) * (10383437877958693417489 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (120699603863724288314585377571214977160025119803829355928703247797063967995841912578740682530604050741690426449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E0AtanP4 * (q11EdgeS003G006082E0AtanDown ^ 2)) = N3.frac (120699603863724288314585377571214977160025119803829355928703247797063967995841912578740682530604050741690426449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120699603863724288314585377571214977160025119803829355928703247797063967995841912578740682530604050741690426449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (120699603863724288314585377571214977160025119803829355928703247797063967995841912578740682530604050741690426449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082E0AtanP4 * (q11EdgeS003G006082E0AtanDown ^ 2)) = q11EdgeS003G006082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E0AtanDown ^ 2) 4 q11EdgeS003G006082E0AtanP4 q11EdgeS003G006082E0AtanP5 q11EdgeS003G006082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4e46013ddcd4020d : q11EdgeS003G006082E0AtanP6 = N3.frac (1253276838613204237288216647622864062300910216169990105736431633173221094738641559792495353261001193904079515235887168874265604766561) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanP6_exact : (q11EdgeS003G006082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G006082E0AtanP6 = N3.frac (1253276838613204237288216647622864062300910216169990105736431633173221094738641559792495353261001193904079515235887168874265604766561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4e46013ddcd4020d
  have hBridge2 : q11EdgeS003G006082E0AtanP5 = N3.frac (120699603863724288314585377571214977160025119803829355928703247797063967995841912578740682530604050741690426449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b8e3ddb6e7c9c129
  have hBridge3 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (101899155433 : Int) * (101899155433 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10383437877958693417489 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082E0AtanDown ^ 2) = (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanDown) := pow_two q11EdgeS003G006082E0AtanDown
  have hBridge10 : (q11EdgeS003G006082E0AtanDown ^ 2) = N3.frac (10383437877958693417489) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120699603863724288314585377571214977160025119803829355928703247797063967995841912578740682530604050741690426449 : Int) * (10383437877958693417489 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1253276838613204237288216647622864062300910216169990105736431633173221094738641559792495353261001193904079515235887168874265604766561 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082E0AtanP5 * (q11EdgeS003G006082E0AtanDown ^ 2)) = N3.frac (1253276838613204237288216647622864062300910216169990105736431633173221094738641559792495353261001193904079515235887168874265604766561) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1253276838613204237288216647622864062300910216169990105736431633173221094738641559792495353261001193904079515235887168874265604766561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1253276838613204237288216647622864062300910216169990105736431633173221094738641559792495353261001193904079515235887168874265604766561 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082E0AtanP5 * (q11EdgeS003G006082E0AtanDown ^ 2)) = q11EdgeS003G006082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082E0AtanDown ^ 2) 5 q11EdgeS003G006082E0AtanP5 q11EdgeS003G006082E0AtanP6 q11EdgeS003G006082E0AtanP5_exact hBridge19
def q11EdgeS003G006082E0AtanSeries : QI := ⟨((14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727 : Rat) / (45045 * 2 ^ 520)), ((14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G006082E0AtanShifted : QI := ⟨((14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727 : Rat) / (45045 * 2 ^ 520)), ((14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G006082E0AtanPositive : QI := ⟨((4359749564291843560190254742828051218616722095634056680036699810131064104912162086067658819407094524367839593056456508256348191374683273317802776430164738585190800322161624307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4359749564294542538225840115505747478396240591152841942652266839140851833246828547901868574953178715386505723757390365786047748221221517987257374039727186545211885923223124749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G006082E0AtanValue : QI := ⟨((1625499913027 : Rat) / 1099511627776), ((1625499913029 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3192981cd0e142df : q11EdgeS003G006082E0AtanSeries.lo = N3.frac (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ded7a9759180c228 : q11EdgeS003G006082E0AtanSeries.hi = N3.frac (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanSeries_exact : atser q11EdgeS003G006082E0AtanRatio = q11EdgeS003G006082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082E0AtanRatio q11EdgeS003G006082E0AtanDown q11EdgeS003G006082E0AtanUp q11EdgeS003G006082E0AtanH0 q11EdgeS003G006082E0AtanP6 q11EdgeS003G006082E0AtanSeries
    q11EdgeS003G006082E0AtanDown_exact q11EdgeS003G006082E0AtanUp_exact q11EdgeS003G006082E0AtanH0_exact q11EdgeS003G006082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082E0AtanDown = N3.frac (101899155433) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082E0AtanUp = N3.frac (50949577717) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G006082E0AtanH0 = N3.frac (8922010418947142114571025078238732021547464146488055291008024157007218072135630322838976468778346053768790570987895604318293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fee7f5578a7dc74
  have hBridge7 : q11EdgeS003G006082E0AtanP6 = N3.frac (1253276838613204237288216647622864062300910216169990105736431633173221094738641559792495353261001193904079515235887168874265604766561) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4e46013ddcd4020d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (101899155433 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101899155433 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G006082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (101899155433 : Int) * (8922010418947142114571025078238732021547464146488055291008024157007218072135630322838976468778346053768790570987895604318293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (909145326455140282543813178565589540144499354249981027176324700825097310435475200524396833022674156157648165837520394546007204412235869 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanH0) = N3.frac (909145326455140282543813178565589540144499354249981027176324700825097310435475200524396833022674156157648165837520394546007204412235869) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (101899155433 : Int) * (1253276838613204237288216647622864062300910216169990105736431633173221094738641559792495353261001193904079515235887168874265604766561 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (127707851378425754741606202595500415049030245734883451734508751919496095346047254812569047228873004074830370615812958280769110493833545019875913 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanP6) = N3.frac (127707851378425754741606202595500415049030245734883451734508751919496095346047254812569047228873004074830370615812958280769110493833545019875913) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (127707851378425754741606202595500415049030245734883451734508751919496095346047254812569047228873004074830370615812958280769110493833545019875913 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (127707851378425754741606202595500415049030245734883451734508751919496095346047254812569047228873004074830370615812958280769110493833545019875913 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanP6) / (13 : Rat)) = N3.frac (127707851378425754741606202595500415049030245734883451734508751919496095346047254812569047228873004074830370615812958280769110493833545019875913) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((909145326455140282543813178565589540144499354249981027176324700825097310435475200524396833022674156157648165837520394546007204412235869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (127707851378425754741606202595500415049030245734883451734508751919496095346047254812569047228873004074830370615812958280769110493833545019875913 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanH0) - ((q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanP6) / (13 : Rat))) = N3.frac (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((909145326455140282543813178565589540144499354249981027176324700825097310435475200524396833022674156157648165837520394546007204412235869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (127707851378425754741606202595500415049030245734883451734508751919496095346047254812569047228873004074830370615812958280769110493833545019875913 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14288160366137113476481543788479964745903936839193561753992921778840677581798688752858008848864574207135852942696006679060213281025720562547100702349038549388817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanH0) + ((q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanP6) / (13 : Rat))) = N3.frac (14288160366137113476481543788479964745903936839193561753992921778840677581798688752858008848864574207135852942696006679060213281025720562547100702349038549388817) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((50949577717 : Int) * 1099511627776 - (101899155433 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G006082E0AtanUp - q11EdgeS003G006082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14288160366137113476481543788479964745903936839193561753992921778840677581798688752858008848864574207135852942696006679060213281025720562547100702349038549388817 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanH0) + ((q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G006082E0AtanUp - q11EdgeS003G006082E0AtanDown)) = N3.frac (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G006082E0AtanSeries.lo = N3.frac (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3192981cd0e142df
  have hBridge52 : q11EdgeS003G006082E0AtanSeries.hi = N3.frac (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ded7a9759180c228
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanH0) - ((q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanP6) / (13 : Rat))) = q11EdgeS003G006082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanH0) + ((q11EdgeS003G006082E0AtanDown * q11EdgeS003G006082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G006082E0AtanUp - q11EdgeS003G006082E0AtanDown)) = q11EdgeS003G006082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e32a722565c2bace : q11EdgeS003G006082E0AtanShifted.lo = N3.frac (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f05624ca1a3af4a : q11EdgeS003G006082E0AtanShifted.hi = N3.frac (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanShifted_exact : atanS q11EdgeS003G006082E0AtanReduced = q11EdgeS003G006082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082E0AtanReduced q11EdgeS003G006082E0AtanRatio q11EdgeS003G006082E0AtanIndex q11EdgeS003G006082E0AtanSeries q11EdgeS003G006082E0AtanShifted
    q11EdgeS003G006082E0AtanIndex_exact q11EdgeS003G006082E0AtanRatio_exact q11EdgeS003G006082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082E0AtanSeries.lo = N3.frac (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3192981cd0e142df
  have hBridge5 : q11EdgeS003G006082E0AtanSeries.hi = N3.frac (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ded7a9759180c228
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G006082E0AtanSeries.lo) = N3.frac (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G006082E0AtanSeries.hi) = N3.frac (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G006082E0AtanShifted.lo = N3.frac (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e32a722565c2bace
  have hBridge17 : q11EdgeS003G006082E0AtanShifted.hi = N3.frac (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f05624ca1a3af4a
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G006082E0AtanSeries.lo) = q11EdgeS003G006082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G006082E0AtanSeries.hi) = q11EdgeS003G006082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G006082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_edc552dd0e94c34a : q11EdgeS003G006082E0AtanPositive.lo = N3.frac (4359749564291843560190254742828051218616722095634056680036699810131064104912162086067658819407094524367839593056456508256348191374683273317802776430164738585190800322161624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0379f8f612e3afc6 : q11EdgeS003G006082E0AtanPositive.hi = N3.frac (4359749564294542538225840115505747478396240591152841942652266839140851833246828547901868574953178715386505723757390365786047748221221517987257374039727186545211885923223124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G006082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082E0AtanPositive_exact : atanP q11EdgeS003G006082E0AtanMagnitude = q11EdgeS003G006082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082E0AtanMagnitude q11EdgeS003G006082E0AtanReduced q11EdgeS003G006082E0AtanShifted q11EdgeS003G006082E0AtanPositive
    q11EdgeS003G006082E0AtanReduced_exact q11EdgeS003G006082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082E0AtanMagnitude = N3.frac (12024885696423143006929) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (1 : Int) * 1114427229050000000000 < (12024885696423143006929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10910458467373143006928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082E0AtanShifted.lo = N3.frac (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e32a722565c2bace
  have hBridge24 : q11EdgeS003G006082E0AtanShifted.hi = N3.frac (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2f05624ca1a3af4a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14288160366277732639930527658542548793119970015436007357329265404331128307045013622833145191222893395548347938536901083172577042354046016611574243160660390366737 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4359749564291843560190254742828051218616722095634056680036699810131064104912162086067658819407094524367839593056456508256348191374683273317802776430164738585190800322161624307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082E0AtanShifted.hi) = N3.frac (4359749564291843560190254742828051218616722095634056680036699810131064104912162086067658819407094524367839593056456508256348191374683273317802776430164738585190800322161624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14288160366136228461071491297999605414919950021317271974389979036520157436147886644917260741388723103638556852777768104591845697224834832611378435882050809311727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4359749564294542538225840115505747478396240591152841942652266839140851833246828547901868574953178715386505723757390365786047748221221517987257374039727186545211885923223124749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082E0AtanShifted.lo) = N3.frac (4359749564294542538225840115505747478396240591152841942652266839140851833246828547901868574953178715386505723757390365786047748221221517987257374039727186545211885923223124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082E0AtanPositive.lo = N3.frac (4359749564291843560190254742828051218616722095634056680036699810131064104912162086067658819407094524367839593056456508256348191374683273317802776430164738585190800322161624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edc552dd0e94c34a
  have hBridge46 : q11EdgeS003G006082E0AtanPositive.hi = N3.frac (4359749564294542538225840115505747478396240591152841942652266839140851833246828547901868574953178715386505723757390365786047748221221517987257374039727186545211885923223124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0379f8f612e3afc6
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4359749564291843560190254742828051218616722095634056680036699810131064104912162086067658819407094524367839593056456508256348191374683273317802776430164738585190800322161624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4359749564291843560190254742828051218616722095634056680036699810131064104912162086067658819407094524367839593056456508256348191374683273317802776430164738585190800322161624307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082E0AtanShifted.hi) = q11EdgeS003G006082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4359749564294542538225840115505747478396240591152841942652266839140851833246828547901868574953178715386505723757390365786047748221221517987257374039727186545211885923223124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4359749564294542538225840115505747478396240591152841942652266839140851833246828547901868574953178715386505723757390365786047748221221517987257374039727186545211885923223124749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082E0AtanShifted.lo) = q11EdgeS003G006082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082E0AtanValue_exact : atanI q11EdgeS003G006082E0AtanArgument = q11EdgeS003G006082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082E0AtanArgument q11EdgeS003G006082E0AtanMagnitude q11EdgeS003G006082E0AtanPositive q11EdgeS003G006082E0AtanValue
    q11EdgeS003G006082E0AtanMagnitude_exact q11EdgeS003G006082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082E0AtanArgument = N3.frac (12024885696423143006929) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (0 : Int) * 1114427229050000000000 ≤ (12024885696423143006929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12024885696423143006929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082E0AtanPositive.lo = N3.frac (4359749564291843560190254742828051218616722095634056680036699810131064104912162086067658819407094524367839593056456508256348191374683273317802776430164738585190800322161624307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edc552dd0e94c34a
  have hBridge10 : q11EdgeS003G006082E0AtanPositive.hi = N3.frac (4359749564294542538225840115505747478396240591152841942652266839140851833246828547901868574953178715386505723757390365786047748221221517987257374039727186545211885923223124749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0379f8f612e3afc6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1625499913027 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4359749564291843560190254742828051218616722095634056680036699810131064104912162086067658819407094524367839593056456508256348191374683273317802776430164738585190800322161624307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1917415802726568464088925860171790807439278937622192292508665331529661485874337578008402140437054056563984155086767681028125575932924751600396145187334272960112748749737951232 rfl
  have hInt13 : (4359749564291843560190254742828051218616722095634056680036699810131064104912162086067658819407094524367839593056456508256348191374683273317802776430164738585190800322161624307 : Int) * 1099511627776 < ((1625499913027 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1031581795927065746605956737700193268792693881658004776336831861988145451306633728485935885739352998613249658643751186944078250489263399001347525317934565439887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G006082E0AtanPositive.lo) = N3.frac (1625499913027) 1099511627776 := root129_rdn_cert (1625499913027 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1625499913029 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4359749564294542538225840115505747478396240591152841942652266839140851833246828547901868574953178715386505723757390365786047748221221517987257374039727186545211885923223124749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1935975937311078219263453662185146604565451802983738607451086755490253690059913234608136763934363968650103877147082825619032576660516284815738134328139835065878453218101428223 rfl
  have hInt17 : (4359749564294542538225840115505747478396240591152841942652266839140851833246828547901868574953178715386505723757390365786047748221221517987257374039727186545211885923223124749 : Int) * 1099511627776 ≤ (1625499913029 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1013021661342555991431428935686837471666521016296458461394410438027553247121058071886201262242043086527129936583436042353171249761671865786005536177129003334121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G006082E0AtanPositive.hi) = N3.frac (1625499913029) 1099511627776 := root129_rup_cert (1625499913029 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082E0AtanValue.lo = N3.frac (1625499913027) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G006082E0AtanValue.hi = N3.frac (1625499913029) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1625499913027 : Int) * 1099511627776 = (1625499913027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082E0AtanPositive.lo) = q11EdgeS003G006082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1625499913029 : Int) * 1099511627776 = (1625499913029 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082E0AtanPositive.hi) = q11EdgeS003G006082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082E0 : EV := ⟨⟨((3077830923 : Rat) / 137438953472), ((24622647773 : Rat) / 1099511627776)⟩, ⟨((1918401567385 : Rat) / 2199023255552), ((1918401567711 : Rat) / 2199023255552)⟩, ⟨((1625499913027 : Rat) / 1099511627776), ((1625499913029 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G006082E0AtU_exact : edge q11EdgeS003G006082E0U q11EdgeS003G006082Y = q11EdgeS003G006082E0 := by
  refine q11Edge082_exact q11EdgeS003G006082E0U q11EdgeS003G006082Y q11EdgeS003G006082E0LogArgument q11EdgeS003G006082E0AtanArgument q11EdgeS003G006082E0LogValue q11EdgeS003G006082E0AtanValue q11EdgeS003G006082E0
    q11EdgeS003G006082E0LogArgument_exact q11EdgeS003G006082E0AtanArgument_exact q11EdgeS003G006082E0LogValue_exact q11EdgeS003G006082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082E0U = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge5 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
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
  have hInt17 : 0 < (5047365536463761605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5047365536463761604999 rfl
  have hInt18 : (0 : Int) * 5047365536463761605000 ≤ (12024885696423143006929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12024885696423143006929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082E0LogValue.lo = N3.frac (1918401567385) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G006082E0LogValue.hi = N3.frac (1918401567711) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1918401567385 : Int) * (2199023255552 : Int) = (1918401567385 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.lo) = N3.frac (1918401567385) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1918401567711 : Int) * (2199023255552 : Int) = (1918401567711 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.hi) = N3.frac (1918401567711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082E0AtanValue.lo = N3.frac (1625499913027) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G006082E0AtanValue.hi = N3.frac (1625499913029) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1918401567385 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-280621688167 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.lo) - (1 : Rat)) = N3.frac (-280621688167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12024885696423143006929 : Int) * (-280621688167 : Int) * (11099274193955508010299120680960000 : Int) = (-3374443724145473864172476558309143 : Int) * 5047365536463761605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3374443724145473864172476558309143) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (1625499913027 : Int) * (8671307964027740633046188032 : Int) = (2830470881087024387241171875 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082E0AtanValue.lo) = N3.frac (2830470881087024387241171875) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3374443724145473864172476558309143 : Int) * 8671307964027740633046188032 + (2830470881087024387241171875 : Int) * 11099274193955508010299120680960000) * (11099274193955508010299120680960000 : Int) = (248559003645917351496223441690857 : Int) * 11099274193955508010299120680960000 * 8671307964027740633046188032 := rfl
  have hBridge57 : ((q11EdgeS003G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082E0AtanValue.lo)) = N3.frac (248559003645917351496223441690857) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1918401567711 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-280621687841 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.hi) - (1 : Rat)) = N3.frac (-280621687841) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12024885696423143006929 : Int) * (-280621687841 : Int) * (11099274193955508010299120680960000 : Int) = (-3374443720225361127138531938050289 : Int) * 5047365536463761605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3374443720225361127138531938050289) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (1625499913029 : Int) * (8671307964027740633046188032 : Int) = (2830470881090506972331953125 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082E0AtanValue.hi) = N3.frac (2830470881090506972331953125) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11099274193955508010299120680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3374443720225361127138531938050289 : Int) * 8671307964027740633046188032 + (2830470881090506972331953125 : Int) * 11099274193955508010299120680960000) * (11099274193955508010299120680960000 : Int) = (248559007570487797446368061949711 : Int) * 11099274193955508010299120680960000 * 8671307964027740633046188032 := rfl
  have hBridge77 : ((q11EdgeS003G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082E0AtanValue.hi)) = N3.frac (248559007570487797446368061949711) (11099274193955508010299120680960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11099274193955508010299120680960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (24622647384 : Int) * 11099274193955508010299120680960000 ≤ (248559003645917351496223441690857 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1006007958192696597583159237804032 rfl
  have hInt80 : (248559003645917351496223441690857 : Int) * 1099511627776 < ((24622647384 : Int)+1) * 11099274193955508010299120680960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093266235762811412715961443155967 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082E0AtanValue.lo))) = N3.frac (24622647384) 1099511627776 := root129_rdn_cert (24622647384 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11099274193955508010299120680960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((24622647773 : Int)-1) * 11099274193955508010299120680960000 < (248559007570487797446368061949711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9598460051681326964946283041652735 rfl
  have hInt84 : (248559007570487797446368061949711 : Int) * 1099511627776 ≤ (24622647773 : Int) * 11099274193955508010299120680960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1500814142274181045352837639307264 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082E0AtanValue.hi))) = N3.frac (24622647773) 1099511627776 := root129_rup_cert (24622647773 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082E0.g.lo = N3.frac (3077830923) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (24622647384 : Int) * 137438953472 = (3077830923 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082E0AtanValue.lo))) = q11EdgeS003G006082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082E0.g.hi = N3.frac (24622647773) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (24622647773 : Int) * 1099511627776 = (24622647773 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082E0AtanValue.hi))) = q11EdgeS003G006082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082E0.l.lo = N3.frac (1918401567385) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1918401567385 : Int) * 2199023255552 = (1918401567385 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.lo) = q11EdgeS003G006082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082E0.l.hi = N3.frac (1918401567711) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1918401567711 : Int) * 2199023255552 = (1918401567711 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082E0LogValue.hi) = q11EdgeS003G006082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082E0.a.lo = N3.frac (1625499913027) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1625499913027 : Int) * 1099511627776 = (1625499913027 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G006082E0AtanValue.lo = q11EdgeS003G006082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082E0.a.hi = N3.frac (1625499913029) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1625499913029 : Int) * 1099511627776 = (1625499913029 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G006082E0AtanValue.hi = q11EdgeS003G006082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082E0_exact : edge (q11EdgeS003G006082X) q11EdgeS003G006082Y = q11EdgeS003G006082E0 := by
  rw [q11EdgeS003G006082E0U_exact]
  exact q11EdgeS003G006082E0AtU_exact

end Li2Lean.P0.Q11Data
end
