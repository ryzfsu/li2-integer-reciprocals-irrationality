/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G035.Coordinates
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
def q11EdgeS002G035082P05U : Rat := ((3808280577585406349213 : Rat) / 2519722417493751122500)
def q11EdgeS002G035082P05LogArgument : Rat := ((14761566781561686841819019865500892905719369 : Rat) / 6349001061220553432808116335970010006250000)
def q11EdgeS002G035082P05AtanArgument : Rat := ((3808280577585406349213 : Rat) / 508493681325000000000)
theorem q11EdgeS002G035082P05U_exact : q11EdgeS002G035082X - pinnedEdge 5 = q11EdgeS002G035082P05U := by
  have hBridge1 : q11EdgeS002G035082X = N3.frac (12026075385784877162801) (5039444834987502245000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5039444834987502245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026075385784877162801 : Int) * 32 - (28 : Int) * 5039444834987502245000) * (2519722417493751122500 : Int) = (3808280577585406349213 : Int) * 5039444834987502245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G035082X - pinnedEdge 5) = N3.frac (3808280577585406349213) (2519722417493751122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G035082P05U = N3.frac (3808280577585406349213) (2519722417493751122500) := rfl
  have hInt9 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3808280577585406349213 : Int) * 2519722417493751122500 = (3808280577585406349213 : Int) * 2519722417493751122500 := rfl
  have hBridge12 : (q11EdgeS002G035082X - pinnedEdge 5) = q11EdgeS002G035082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G035082P05LogArgument_exact : q11EdgeS002G035082P05U ^ 2 + q11EdgeS002G035082Y ^ 2 = q11EdgeS002G035082P05LogArgument := by
  have hBridge1 : q11EdgeS002G035082P05U = N3.frac (3808280577585406349213) (2519722417493751122500) := rfl
  have hInt2 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3808280577585406349213 : Int) * (3808280577585406349213 : Int) * (6349001061220553432808116335970010006250000 : Int) = (14503000957614236188063394865500892905719369 : Int) * 2519722417493751122500 * 2519722417493751122500 := rfl
  have hBridge6 : (q11EdgeS002G035082P05U * q11EdgeS002G035082P05U) = N3.frac (14503000957614236188063394865500892905719369) (6349001061220553432808116335970010006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05U ^ 2) = (q11EdgeS002G035082P05U * q11EdgeS002G035082P05U) := pow_two q11EdgeS002G035082P05U
  have hBridge8 : (q11EdgeS002G035082P05U ^ 2) = N3.frac (14503000957614236188063394865500892905719369) (6349001061220553432808116335970010006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt10 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (203397472530000000 : Int) * (203397472530000000 : Int) * (1015840169795288549249298613755201601 : Int) = (41370531831592104600900000000000000 : Int) * 1007888966997500449 * 1007888966997500449 := rfl
  have hBridge14 : (q11EdgeS002G035082Y * q11EdgeS002G035082Y) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G035082Y ^ 2) = (q11EdgeS002G035082Y * q11EdgeS002G035082Y) := pow_two q11EdgeS002G035082Y
  have hBridge16 : (q11EdgeS002G035082Y ^ 2) = N3.frac (41370531831592104600900000000000000) (1015840169795288549249298613755201601) := hBridge15.trans hBridge14
  have hInt17 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015840169795288549249298613755201601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((14503000957614236188063394865500892905719369 : Int) * 1015840169795288549249298613755201601 + (41370531831592104600900000000000000 : Int) * 6349001061220553432808116335970010006250000) * (6349001061220553432808116335970010006250000 : Int) = (14761566781561686841819019865500892905719369 : Int) * 6349001061220553432808116335970010006250000 * 1015840169795288549249298613755201601 := rfl
  have hBridge21 : ((q11EdgeS002G035082P05U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = N3.frac (14761566781561686841819019865500892905719369) (6349001061220553432808116335970010006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G035082P05LogArgument = N3.frac (14761566781561686841819019865500892905719369) (6349001061220553432808116335970010006250000) := rfl
  have hInt23 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14761566781561686841819019865500892905719369 : Int) * 6349001061220553432808116335970010006250000 = (14761566781561686841819019865500892905719369 : Int) * 6349001061220553432808116335970010006250000 := rfl
  have hBridge26 : ((q11EdgeS002G035082P05U ^ 2) + (q11EdgeS002G035082Y ^ 2)) = q11EdgeS002G035082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G035082P05AtanArgument_exact : q11EdgeS002G035082P05U / q11EdgeS002G035082Y = q11EdgeS002G035082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G035082P05U = N3.frac (3808280577585406349213) (2519722417493751122500) := rfl
  have hBridge2 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
  have hInt3 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (508493681325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (203397472530000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3808280577585406349213 : Int) * 1007888966997500449 * (508493681325000000000 : Int) = (3808280577585406349213 : Int) * 2519722417493751122500 * (203397472530000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G035082P05U / q11EdgeS002G035082Y) = N3.frac (3808280577585406349213) (508493681325000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G035082P05AtanArgument = N3.frac (3808280577585406349213) (508493681325000000000) := rfl
  have hInt10 : (508493681325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (508493681325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3808280577585406349213 : Int) * 508493681325000000000 = (3808280577585406349213 : Int) * 508493681325000000000 := rfl
  have hBridge13 : (q11EdgeS002G035082P05U / q11EdgeS002G035082Y) = q11EdgeS002G035082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G035082P05LogK : Int := 1
def q11EdgeS002G035082P05LogDown : Rat := ((79887145651 : Rat) / 68719476736)
def q11EdgeS002G035082P05LogUp : Rat := ((1278194330417 : Rat) / 1099511627776)
def q11EdgeS002G035082P05LogY : Rat := ((11167668915 : Rat) / 148606622387)
theorem q11EdgeS002G035082P05LogK_exact : logRed q11EdgeS002G035082P05LogArgument = q11EdgeS002G035082P05LogK := by
  have hBridge1 : q11EdgeS002G035082P05LogArgument = N3.frac (14761566781561686841819019865500892905719369) (6349001061220553432808116335970010006250000) := rfl
  have hInt2 : (6349001061220553432808116335970010006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1011750985244325977886451661327758000929271 : Int) * 14761566781561686841819019865500892905719369 + (2352343241241133155720927954535072102672439 : Int) * 6349001061220553432808116335970010006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G035082P05LogArgument.num = (14761566781561686841819019865500892905719369 : Int) ∧ q11EdgeS002G035082P05LogArgument.den = (6349001061220553432808116335970010006250000 : Nat) := N3.canonical hInt2 (-1011750985244325977886451661327758000929271) (2352343241241133155720927954535072102672439) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14761566781561686841819019865500892905719369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14761566781561686841819019865500892905719369 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14761566781561686841819019865500892905719369 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6349001061220553432808116335970010006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6349001061220553432808116335970010006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6349001061220553432808116335970010006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12698002122441106865616232671940020012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14761566781561686841819019865500892905719369 : Int) * 1 * (12698002122441106865616232671940020012500000 : Int) = (14761566781561686841819019865500892905719369 : Int) * 6349001061220553432808116335970010006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G035082P05LogArgument / pow2z (1 : Int)) = N3.frac (14761566781561686841819019865500892905719369) (12698002122441106865616232671940020012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12698002122441106865616232671940020012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12698002122441106865616232671940020012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14761566781561686841819019865500892905719369 : Int) * 3 ≤ (4 : Int) * 12698002122441106865616232671940020012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6507308145079366937007871091257401332841893 rfl
  have hBridge42 : (q11EdgeS002G035082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12698002122441106865616232671940020012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12698002122441106865616232671940020012499999 rfl
  have hInt45 : (2 : Int) * 12698002122441106865616232671940020012500000 ≤ (14761566781561686841819019865500892905719369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18888696099802846794224594252622638692158107 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G035082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G035082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G035082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14761566781561686841819019865500892905719369 : Int) - (Nat.log2 6349001061220553432808116335970010006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G035082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G035082P05LogDown_exact : rdn (q11EdgeS002G035082P05LogArgument / pow2z q11EdgeS002G035082P05LogK) = q11EdgeS002G035082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G035082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P05LogArgument = N3.frac (14761566781561686841819019865500892905719369) (6349001061220553432808116335970010006250000) := rfl
  have hInt10 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12698002122441106865616232671940020012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14761566781561686841819019865500892905719369 : Int) * 1 * (12698002122441106865616232671940020012500000 : Int) = (14761566781561686841819019865500892905719369 : Int) * 6349001061220553432808116335970010006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P05LogArgument / pow2z q11EdgeS002G035082P05LogK) = N3.frac (14761566781561686841819019865500892905719369) (12698002122441106865616232671940020012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12698002122441106865616232671940020012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278194330416 : Int) * 12698002122441106865616232671940020012500000 ≤ (14761566781561686841819019865500892905719369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4462285314550147782930872757876459241593344 rfl
  have hInt18 : (14761566781561686841819019865500892905719369 : Int) * 1099511627776 < ((1278194330416 : Int)+1) * 12698002122441106865616232671940020012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8235716807890959082685359914063560770906655 rfl
  have hBridge19 : (rdn (q11EdgeS002G035082P05LogArgument / pow2z q11EdgeS002G035082P05LogK)) = N3.frac (1278194330416) 1099511627776 := root129_rdn_cert (1278194330416 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P05LogDown = N3.frac (79887145651) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278194330416 : Int) * 68719476736 = (79887145651 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G035082P05LogArgument / pow2z q11EdgeS002G035082P05LogK)) = q11EdgeS002G035082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P05LogUp_exact : rup (q11EdgeS002G035082P05LogArgument / pow2z q11EdgeS002G035082P05LogK) = q11EdgeS002G035082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G035082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G035082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G035082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P05LogArgument = N3.frac (14761566781561686841819019865500892905719369) (6349001061220553432808116335970010006250000) := rfl
  have hInt10 : (6349001061220553432808116335970010006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12698002122441106865616232671940020012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14761566781561686841819019865500892905719369 : Int) * 1 * (12698002122441106865616232671940020012500000 : Int) = (14761566781561686841819019865500892905719369 : Int) * 6349001061220553432808116335970010006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P05LogArgument / pow2z q11EdgeS002G035082P05LogK) = N3.frac (14761566781561686841819019865500892905719369) (12698002122441106865616232671940020012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12698002122441106865616232671940020012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278194330417 : Int)-1) * 12698002122441106865616232671940020012500000 < (14761566781561686841819019865500892905719369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4462285314550147782930872757876459241593343 rfl
  have hInt18 : (14761566781561686841819019865500892905719369 : Int) * 1099511627776 ≤ (1278194330417 : Int) * 12698002122441106865616232671940020012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8235716807890959082685359914063560770906656 rfl
  have hBridge19 : (rup (q11EdgeS002G035082P05LogArgument / pow2z q11EdgeS002G035082P05LogK)) = N3.frac (1278194330417) 1099511627776 := root129_rup_cert (1278194330417 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G035082P05LogUp = N3.frac (1278194330417) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278194330417 : Int) * 1099511627776 = (1278194330417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G035082P05LogArgument / pow2z q11EdgeS002G035082P05LogK)) = q11EdgeS002G035082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G035082P05LogY_exact : logCoordinate q11EdgeS002G035082P05LogDown = q11EdgeS002G035082P05LogY := by
  have hBridge1 : q11EdgeS002G035082P05LogDown = N3.frac (79887145651) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((79887145651 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (11167668915 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G035082P05LogDown - (1 : Rat)) = N3.frac (11167668915) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((79887145651 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (148606622387 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G035082P05LogDown + (1 : Rat)) = N3.frac (148606622387) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11167668915 : Int) * 68719476736 * (148606622387 : Int) = (11167668915 : Int) * 68719476736 * (148606622387 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G035082P05LogDown - (1 : Rat)) / (q11EdgeS002G035082P05LogDown + (1 : Rat))) = N3.frac (11167668915) (148606622387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G035082P05LogDown = ((q11EdgeS002G035082P05LogDown - (1 : Rat)) / (q11EdgeS002G035082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G035082P05LogDown = N3.frac (11167668915) (148606622387) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt23 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11167668915 : Int) * 148606622387 = (11167668915 : Int) * 148606622387 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G035082P05LogDown = q11EdgeS002G035082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G035082P05LogH0 : Rat := ((405220970314358741791761607626445665054514418118764930977890217209155463224658159973629817123731303875050011841148 : Rat) / 404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373)
def q11EdgeS002G035082P05LogH1 : Rat := ((18376849916312090442219789015743555551909583718702084580990073928140403850777308240766777997 : Rat) / 54943622192431641376270477586246520109101211532040197325538044251150914657683595009362398151)
def q11EdgeS002G035082P05LogH2 : Rat := ((832675456386787051833723551144538615662563617370357729276503067580768 : Rat) / 4146576766285237396043423107911204376553323934653648535690866499329465)
def q11EdgeS002G035082P05LogH3 : Rat := ((5388371652510085485695053214565693829565189671 : Rat) / 37552891183934322058264090688523083934144336797)
def q11EdgeS002G035082P05LogH4 : Rat := ((244045661850952020850484 : Rat) / 2186308893509968548199131)
def q11EdgeS002G035082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P05LogP1 : Rat := ((124716828995057277225 : Rat) / 22083928217272409577769)
def q11EdgeS002G035082P05LogP2 : Rat := ((15554287434582359577776269558430503700625 : Rat) / 487699885505640546211221956993806284859017361)
def q11EdgeS002G035082P05LogP3 : Rat := ((1939881406118776295126228659478368487013721674229199030765625 : Rat) / 10770329263078538691021878202366764614424218012087398794002250647609)
def q11EdgeS002G035082P05LogP4 : Rat := ((241935857597606680881689093190012379898817595157831708470238399583751819625390625 : Rat) / 237851178322214897732772630243491429043728188450390464612718806282038591591703874499404321)
def q11EdgeS002G035082P05LogP5 : Rat := ((30173472979773241355342340539457756730344499724832687272903229565047439119356525997518014789541015625 : Rat) / 5252688348461453237037160500803814058054751327644043905381934952006803379261383974629681320319289754325624139849)
def q11EdgeS002G035082P05LogP6 : Rat := ((3763139869805360688791986607136698344355790442931022019839236658763534408394485121575839230533845949016401915273681640625 : Rat) / 115999992435125898293387468678332631622483250548135994596698797626474376610197826763556027415132432951553852910389496232506659897416881)
theorem q11EdgeS002G035082P05LogH6_exact : hsum (q11EdgeS002G035082P05LogY ^ 2) 6 0 = q11EdgeS002G035082P05LogH6 := by
  have hBridge1 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt2 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge6 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge8 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G035082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G035082P05LogH5_exact : hsum (q11EdgeS002G035082P05LogY ^ 2) 5 1 = q11EdgeS002G035082P05LogH5 := by
  have hBridge1 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt2 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge6 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge8 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124716828995057277225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 22083928217272409577769 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH6)) = q11EdgeS002G035082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P05LogY ^ 2) 5 0 q11EdgeS002G035082P05LogH6 q11EdgeS002G035082P05LogH5 q11EdgeS002G035082P05LogH6_exact hBridge32
theorem q11EdgeS002G035082P05LogH4_exact : hsum (q11EdgeS002G035082P05LogY ^ 2) 4 2 = q11EdgeS002G035082P05LogH4 := by
  have hBridge1 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt2 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge6 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge8 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P05LogH4 = N3.frac (244045661850952020850484) (2186308893509968548199131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (242923210389996505355459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124716828995057277225 : Int) * (1 : Int) * (242923210389996505355459 : Int) = (124716828995057277225 : Int) * 22083928217272409577769 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH5) = N3.frac (124716828995057277225) (242923210389996505355459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (242923210389996505355459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2186308893509968548199131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 242923210389996505355459 + (124716828995057277225 : Int) * 9) * (2186308893509968548199131 : Int) = (244045661850952020850484 : Int) * 9 * 242923210389996505355459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH5)) = N3.frac (244045661850952020850484) (2186308893509968548199131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2186308893509968548199131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2186308893509968548199131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (244045661850952020850484 : Int) * 2186308893509968548199131 = (244045661850952020850484 : Int) * 2186308893509968548199131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH5)) = q11EdgeS002G035082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P05LogY ^ 2) 4 1 q11EdgeS002G035082P05LogH5 q11EdgeS002G035082P05LogH4 q11EdgeS002G035082P05LogH5_exact hBridge32
theorem q11EdgeS002G035082P05LogH3_exact : hsum (q11EdgeS002G035082P05LogY ^ 2) 3 3 = q11EdgeS002G035082P05LogH3 := by
  have hBridge1 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt2 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge6 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge8 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P05LogH3 = N3.frac (5388371652510085485695053214565693829565189671) (37552891183934322058264090688523083934144336797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P05LogH4 = N3.frac (244045661850952020850484) (2186308893509968548199131) := rfl
  have hInt19 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2186308893509968548199131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5364698740562046008323441526931869133449190971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124716828995057277225 : Int) * (244045661850952020850484 : Int) * (5364698740562046008323441526931869133449190971 : Int) = (3381844564005639624515955376260670873714100 : Int) * 22083928217272409577769 * 2186308893509968548199131 := rfl
  have hBridge23 : ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH4) = N3.frac (3381844564005639624515955376260670873714100) (5364698740562046008323441526931869133449190971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5364698740562046008323441526931869133449190971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37552891183934322058264090688523083934144336797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5364698740562046008323441526931869133449190971 + (3381844564005639624515955376260670873714100 : Int) * 7) * (37552891183934322058264090688523083934144336797 : Int) = (5388371652510085485695053214565693829565189671 : Int) * 7 * 5364698740562046008323441526931869133449190971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH4)) = N3.frac (5388371652510085485695053214565693829565189671) (37552891183934322058264090688523083934144336797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37552891183934322058264090688523083934144336797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37552891183934322058264090688523083934144336797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5388371652510085485695053214565693829565189671 : Int) * 37552891183934322058264090688523083934144336797 = (5388371652510085485695053214565693829565189671 : Int) * 37552891183934322058264090688523083934144336797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH4)) = q11EdgeS002G035082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P05LogY ^ 2) 3 2 q11EdgeS002G035082P05LogH4 q11EdgeS002G035082P05LogH3 q11EdgeS002G035082P05LogH4_exact hBridge32
theorem q11EdgeS002G035082P05LogH2_exact : hsum (q11EdgeS002G035082P05LogY ^ 2) 2 4 = q11EdgeS002G035082P05LogH2 := by
  have hBridge1 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt2 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge6 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge8 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P05LogH2 = N3.frac (832675456386787051833723551144538615662563617370357729276503067580768) (4146576766285237396043423107911204376553323934653648535690866499329465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P05LogH3 = N3.frac (5388371652510085485695053214565693829565189671) (37552891183934322058264090688523083934144336797) := rfl
  have hInt19 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37552891183934322058264090688523083934144336797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (829315353257047479208684621582240875310664786930729707138173299865893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124716828995057277225 : Int) * (5388371652510085485695053214565693829565189671 : Int) * (829315353257047479208684621582240875310664786930729707138173299865893 : Int) = (672020625947914525007785912459548070379766087925604427665953542975 : Int) * 22083928217272409577769 * 37552891183934322058264090688523083934144336797 := rfl
  have hBridge23 : ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH3) = N3.frac (672020625947914525007785912459548070379766087925604427665953542975) (829315353257047479208684621582240875310664786930729707138173299865893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (829315353257047479208684621582240875310664786930729707138173299865893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4146576766285237396043423107911204376553323934653648535690866499329465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 829315353257047479208684621582240875310664786930729707138173299865893 + (672020625947914525007785912459548070379766087925604427665953542975 : Int) * 5) * (4146576766285237396043423107911204376553323934653648535690866499329465 : Int) = (832675456386787051833723551144538615662563617370357729276503067580768 : Int) * 5 * 829315353257047479208684621582240875310664786930729707138173299865893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH3)) = N3.frac (832675456386787051833723551144538615662563617370357729276503067580768) (4146576766285237396043423107911204376553323934653648535690866499329465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4146576766285237396043423107911204376553323934653648535690866499329465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4146576766285237396043423107911204376553323934653648535690866499329465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (832675456386787051833723551144538615662563617370357729276503067580768 : Int) * 4146576766285237396043423107911204376553323934653648535690866499329465 = (832675456386787051833723551144538615662563617370357729276503067580768 : Int) * 4146576766285237396043423107911204376553323934653648535690866499329465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH3)) = q11EdgeS002G035082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P05LogY ^ 2) 2 3 q11EdgeS002G035082P05LogH3 q11EdgeS002G035082P05LogH2 q11EdgeS002G035082P05LogH3_exact hBridge32
theorem q11EdgeS002G035082P05LogH1_exact : hsum (q11EdgeS002G035082P05LogY ^ 2) 1 5 = q11EdgeS002G035082P05LogH1 := by
  have hBridge1 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt2 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge6 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge8 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P05LogH1 = N3.frac (18376849916312090442219789015743555551909583718702084580990073928140403850777308240766777997) (54943622192431641376270477586246520109101211532040197325538044251150914657683595009362398151) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P05LogH2 = N3.frac (832675456386787051833723551144538615662563617370357729276503067580768) (4146576766285237396043423107911204376553323934653648535690866499329465) := rfl
  have hInt19 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4146576766285237396043423107911204376553323934653648535690866499329465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18314540730810547125423492528748840036367070510680065775179348083716971552561198336454132717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124716828995057277225 : Int) * (832675456386787051833723551144538615662563617370357729276503067580768 : Int) * (18314540730810547125423492528748840036367070510680065775179348083716971552561198336454132717 : Int) = (20769728500514438932098828998238505180837736007339601936908614807810766072036634770881760 : Int) * 22083928217272409577769 * 4146576766285237396043423107911204376553323934653648535690866499329465 := rfl
  have hBridge23 : ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH2) = N3.frac (20769728500514438932098828998238505180837736007339601936908614807810766072036634770881760) (18314540730810547125423492528748840036367070510680065775179348083716971552561198336454132717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18314540730810547125423492528748840036367070510680065775179348083716971552561198336454132717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54943622192431641376270477586246520109101211532040197325538044251150914657683595009362398151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18314540730810547125423492528748840036367070510680065775179348083716971552561198336454132717 + (20769728500514438932098828998238505180837736007339601936908614807810766072036634770881760 : Int) * 3) * (54943622192431641376270477586246520109101211532040197325538044251150914657683595009362398151 : Int) = (18376849916312090442219789015743555551909583718702084580990073928140403850777308240766777997 : Int) * 3 * 18314540730810547125423492528748840036367070510680065775179348083716971552561198336454132717 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH2)) = N3.frac (18376849916312090442219789015743555551909583718702084580990073928140403850777308240766777997) (54943622192431641376270477586246520109101211532040197325538044251150914657683595009362398151) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54943622192431641376270477586246520109101211532040197325538044251150914657683595009362398151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54943622192431641376270477586246520109101211532040197325538044251150914657683595009362398151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18376849916312090442219789015743555551909583718702084580990073928140403850777308240766777997 : Int) * 54943622192431641376270477586246520109101211532040197325538044251150914657683595009362398151 = (18376849916312090442219789015743555551909583718702084580990073928140403850777308240766777997 : Int) * 54943622192431641376270477586246520109101211532040197325538044251150914657683595009362398151 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH2)) = q11EdgeS002G035082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P05LogY ^ 2) 1 4 q11EdgeS002G035082P05LogH2 q11EdgeS002G035082P05LogH1 q11EdgeS002G035082P05LogH2_exact hBridge32
theorem q11EdgeS002G035082P05LogH0_exact : hsum (q11EdgeS002G035082P05LogY ^ 2) 0 6 = q11EdgeS002G035082P05LogH0 := by
  have hBridge1 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt2 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge6 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge8 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G035082P05LogH0 = N3.frac (405220970314358741791761607626445665054514418118764930977890217209155463224658159973629817123731303875050011841148) (404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G035082P05LogH1 = N3.frac (18376849916312090442219789015743555551909583718702084580990073928140403850777308240766777997) (54943622192431641376270477586246520109101211532040197325538044251150914657683595009362398151) := rfl
  have hInt19 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54943622192431641376270477586246520109101211532040197325538044251150914657683595009362398151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124716828995057277225 : Int) * (18376849916312090442219789015743555551909583718702084580990073928140403850777308240766777997 : Int) * (404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373 : Int) = (763967482826842539900249064551982584298565890173550263481225904631603021531593927144355459145992791976953072775 : Int) * 22083928217272409577769 * 54943622192431641376270477586246520109101211532040197325538044251150914657683595009362398151 := rfl
  have hBridge23 : ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH1) = N3.frac (763967482826842539900249064551982584298565890173550263481225904631603021531593927144355459145992791976953072775) (404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373 + (763967482826842539900249064551982584298565890173550263481225904631603021531593927144355459145992791976953072775 : Int) * 1) * (404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373 : Int) = (405220970314358741791761607626445665054514418118764930977890217209155463224658159973629817123731303875050011841148 : Int) * 1 * 404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH1)) = N3.frac (405220970314358741791761607626445665054514418118764930977890217209155463224658159973629817123731303875050011841148) (404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (405220970314358741791761607626445665054514418118764930977890217209155463224658159973629817123731303875050011841148 : Int) * 404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373 = (405220970314358741791761607626445665054514418118764930977890217209155463224658159973629817123731303875050011841148 : Int) * 404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G035082P05LogY ^ 2) * q11EdgeS002G035082P05LogH1)) = q11EdgeS002G035082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G035082P05LogY ^ 2) 0 5 q11EdgeS002G035082P05LogH1 q11EdgeS002G035082P05LogH0 q11EdgeS002G035082P05LogH1_exact hBridge32
theorem q11EdgeS002G035082P05LogP0_exact : (q11EdgeS002G035082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P05LogP0 := by
  have hBridge1 : q11EdgeS002G035082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G035082P05LogP1_exact : (q11EdgeS002G035082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P05LogP1 := by
  have hBridge1 : q11EdgeS002G035082P05LogP1 = N3.frac (124716828995057277225) (22083928217272409577769) := rfl
  have hBridge2 : q11EdgeS002G035082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt4 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge8 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge10 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (124716828995057277225 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 1 * 22083928217272409577769 := rfl
  have hBridge15 : (q11EdgeS002G035082P05LogP0 * (q11EdgeS002G035082P05LogY ^ 2)) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124716828995057277225 : Int) * 22083928217272409577769 = (124716828995057277225 : Int) * 22083928217272409577769 := rfl
  have hBridge19 : (q11EdgeS002G035082P05LogP0 * (q11EdgeS002G035082P05LogY ^ 2)) = q11EdgeS002G035082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P05LogY ^ 2) 0 q11EdgeS002G035082P05LogP0 q11EdgeS002G035082P05LogP1 q11EdgeS002G035082P05LogP0_exact hBridge19
theorem q11EdgeS002G035082P05LogP2_exact : (q11EdgeS002G035082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P05LogP2 := by
  have hBridge1 : q11EdgeS002G035082P05LogP2 = N3.frac (15554287434582359577776269558430503700625) (487699885505640546211221956993806284859017361) := rfl
  have hBridge2 : q11EdgeS002G035082P05LogP1 = N3.frac (124716828995057277225) (22083928217272409577769) := rfl
  have hBridge3 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt4 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge8 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge10 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge9.trans hBridge8
  have hInt11 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (487699885505640546211221956993806284859017361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124716828995057277225 : Int) * (124716828995057277225 : Int) * (487699885505640546211221956993806284859017361 : Int) = (15554287434582359577776269558430503700625 : Int) * 22083928217272409577769 * 22083928217272409577769 := rfl
  have hBridge15 : (q11EdgeS002G035082P05LogP1 * (q11EdgeS002G035082P05LogY ^ 2)) = N3.frac (15554287434582359577776269558430503700625) (487699885505640546211221956993806284859017361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (487699885505640546211221956993806284859017361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (487699885505640546211221956993806284859017361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15554287434582359577776269558430503700625 : Int) * 487699885505640546211221956993806284859017361 = (15554287434582359577776269558430503700625 : Int) * 487699885505640546211221956993806284859017361 := rfl
  have hBridge19 : (q11EdgeS002G035082P05LogP1 * (q11EdgeS002G035082P05LogY ^ 2)) = q11EdgeS002G035082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P05LogY ^ 2) 1 q11EdgeS002G035082P05LogP1 q11EdgeS002G035082P05LogP2 q11EdgeS002G035082P05LogP1_exact hBridge19
theorem q11EdgeS002G035082P05LogP3_exact : (q11EdgeS002G035082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P05LogP3 := by
  have hBridge1 : q11EdgeS002G035082P05LogP3 = N3.frac (1939881406118776295126228659478368487013721674229199030765625) (10770329263078538691021878202366764614424218012087398794002250647609) := rfl
  have hBridge2 : q11EdgeS002G035082P05LogP2 = N3.frac (15554287434582359577776269558430503700625) (487699885505640546211221956993806284859017361) := rfl
  have hBridge3 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt4 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge8 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge10 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge9.trans hBridge8
  have hInt11 : (487699885505640546211221956993806284859017361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10770329263078538691021878202366764614424218012087398794002250647609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15554287434582359577776269558430503700625 : Int) * (124716828995057277225 : Int) * (10770329263078538691021878202366764614424218012087398794002250647609 : Int) = (1939881406118776295126228659478368487013721674229199030765625 : Int) * 487699885505640546211221956993806284859017361 * 22083928217272409577769 := rfl
  have hBridge15 : (q11EdgeS002G035082P05LogP2 * (q11EdgeS002G035082P05LogY ^ 2)) = N3.frac (1939881406118776295126228659478368487013721674229199030765625) (10770329263078538691021878202366764614424218012087398794002250647609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10770329263078538691021878202366764614424218012087398794002250647609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10770329263078538691021878202366764614424218012087398794002250647609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1939881406118776295126228659478368487013721674229199030765625 : Int) * 10770329263078538691021878202366764614424218012087398794002250647609 = (1939881406118776295126228659478368487013721674229199030765625 : Int) * 10770329263078538691021878202366764614424218012087398794002250647609 := rfl
  have hBridge19 : (q11EdgeS002G035082P05LogP2 * (q11EdgeS002G035082P05LogY ^ 2)) = q11EdgeS002G035082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P05LogY ^ 2) 2 q11EdgeS002G035082P05LogP2 q11EdgeS002G035082P05LogP3 q11EdgeS002G035082P05LogP2_exact hBridge19
theorem q11EdgeS002G035082P05LogP4_exact : (q11EdgeS002G035082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P05LogP4 := by
  have hBridge1 : q11EdgeS002G035082P05LogP4 = N3.frac (241935857597606680881689093190012379898817595157831708470238399583751819625390625) (237851178322214897732772630243491429043728188450390464612718806282038591591703874499404321) := rfl
  have hBridge2 : q11EdgeS002G035082P05LogP3 = N3.frac (1939881406118776295126228659478368487013721674229199030765625) (10770329263078538691021878202366764614424218012087398794002250647609) := rfl
  have hBridge3 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt4 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge8 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge10 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge9.trans hBridge8
  have hInt11 : (10770329263078538691021878202366764614424218012087398794002250647609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (237851178322214897732772630243491429043728188450390464612718806282038591591703874499404321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1939881406118776295126228659478368487013721674229199030765625 : Int) * (124716828995057277225 : Int) * (237851178322214897732772630243491429043728188450390464612718806282038591591703874499404321 : Int) = (241935857597606680881689093190012379898817595157831708470238399583751819625390625 : Int) * 10770329263078538691021878202366764614424218012087398794002250647609 * 22083928217272409577769 := rfl
  have hBridge15 : (q11EdgeS002G035082P05LogP3 * (q11EdgeS002G035082P05LogY ^ 2)) = N3.frac (241935857597606680881689093190012379898817595157831708470238399583751819625390625) (237851178322214897732772630243491429043728188450390464612718806282038591591703874499404321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (237851178322214897732772630243491429043728188450390464612718806282038591591703874499404321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (237851178322214897732772630243491429043728188450390464612718806282038591591703874499404321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (241935857597606680881689093190012379898817595157831708470238399583751819625390625 : Int) * 237851178322214897732772630243491429043728188450390464612718806282038591591703874499404321 = (241935857597606680881689093190012379898817595157831708470238399583751819625390625 : Int) * 237851178322214897732772630243491429043728188450390464612718806282038591591703874499404321 := rfl
  have hBridge19 : (q11EdgeS002G035082P05LogP3 * (q11EdgeS002G035082P05LogY ^ 2)) = q11EdgeS002G035082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P05LogY ^ 2) 3 q11EdgeS002G035082P05LogP3 q11EdgeS002G035082P05LogP4 q11EdgeS002G035082P05LogP3_exact hBridge19
theorem q11EdgeS002G035082P05LogP5_exact : (q11EdgeS002G035082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P05LogP5 := by
  have hBridge1 : q11EdgeS002G035082P05LogP5 = N3.frac (30173472979773241355342340539457756730344499724832687272903229565047439119356525997518014789541015625) (5252688348461453237037160500803814058054751327644043905381934952006803379261383974629681320319289754325624139849) := rfl
  have hBridge2 : q11EdgeS002G035082P05LogP4 = N3.frac (241935857597606680881689093190012379898817595157831708470238399583751819625390625) (237851178322214897732772630243491429043728188450390464612718806282038591591703874499404321) := rfl
  have hBridge3 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt4 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge8 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge10 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge9.trans hBridge8
  have hInt11 : (237851178322214897732772630243491429043728188450390464612718806282038591591703874499404321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5252688348461453237037160500803814058054751327644043905381934952006803379261383974629681320319289754325624139849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (241935857597606680881689093190012379898817595157831708470238399583751819625390625 : Int) * (124716828995057277225 : Int) * (5252688348461453237037160500803814058054751327644043905381934952006803379261383974629681320319289754325624139849 : Int) = (30173472979773241355342340539457756730344499724832687272903229565047439119356525997518014789541015625 : Int) * 237851178322214897732772630243491429043728188450390464612718806282038591591703874499404321 * 22083928217272409577769 := rfl
  have hBridge15 : (q11EdgeS002G035082P05LogP4 * (q11EdgeS002G035082P05LogY ^ 2)) = N3.frac (30173472979773241355342340539457756730344499724832687272903229565047439119356525997518014789541015625) (5252688348461453237037160500803814058054751327644043905381934952006803379261383974629681320319289754325624139849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5252688348461453237037160500803814058054751327644043905381934952006803379261383974629681320319289754325624139849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5252688348461453237037160500803814058054751327644043905381934952006803379261383974629681320319289754325624139849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30173472979773241355342340539457756730344499724832687272903229565047439119356525997518014789541015625 : Int) * 5252688348461453237037160500803814058054751327644043905381934952006803379261383974629681320319289754325624139849 = (30173472979773241355342340539457756730344499724832687272903229565047439119356525997518014789541015625 : Int) * 5252688348461453237037160500803814058054751327644043905381934952006803379261383974629681320319289754325624139849 := rfl
  have hBridge19 : (q11EdgeS002G035082P05LogP4 * (q11EdgeS002G035082P05LogY ^ 2)) = q11EdgeS002G035082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P05LogY ^ 2) 4 q11EdgeS002G035082P05LogP4 q11EdgeS002G035082P05LogP5 q11EdgeS002G035082P05LogP4_exact hBridge19
theorem q11EdgeS002G035082P05LogP6_exact : (q11EdgeS002G035082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P05LogP6 := by
  have hBridge1 : q11EdgeS002G035082P05LogP6 = N3.frac (3763139869805360688791986607136698344355790442931022019839236658763534408394485121575839230533845949016401915273681640625) (115999992435125898293387468678332631622483250548135994596698797626474376610197826763556027415132432951553852910389496232506659897416881) := rfl
  have hBridge2 : q11EdgeS002G035082P05LogP5 = N3.frac (30173472979773241355342340539457756730344499724832687272903229565047439119356525997518014789541015625) (5252688348461453237037160500803814058054751327644043905381934952006803379261383974629681320319289754325624139849) := rfl
  have hBridge3 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hInt4 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge8 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge10 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge9.trans hBridge8
  have hInt11 : (5252688348461453237037160500803814058054751327644043905381934952006803379261383974629681320319289754325624139849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115999992435125898293387468678332631622483250548135994596698797626474376610197826763556027415132432951553852910389496232506659897416881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30173472979773241355342340539457756730344499724832687272903229565047439119356525997518014789541015625 : Int) * (124716828995057277225 : Int) * (115999992435125898293387468678332631622483250548135994596698797626474376610197826763556027415132432951553852910389496232506659897416881 : Int) = (3763139869805360688791986607136698344355790442931022019839236658763534408394485121575839230533845949016401915273681640625 : Int) * 5252688348461453237037160500803814058054751327644043905381934952006803379261383974629681320319289754325624139849 * 22083928217272409577769 := rfl
  have hBridge15 : (q11EdgeS002G035082P05LogP5 * (q11EdgeS002G035082P05LogY ^ 2)) = N3.frac (3763139869805360688791986607136698344355790442931022019839236658763534408394485121575839230533845949016401915273681640625) (115999992435125898293387468678332631622483250548135994596698797626474376610197826763556027415132432951553852910389496232506659897416881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (115999992435125898293387468678332631622483250548135994596698797626474376610197826763556027415132432951553852910389496232506659897416881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (115999992435125898293387468678332631622483250548135994596698797626474376610197826763556027415132432951553852910389496232506659897416881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3763139869805360688791986607136698344355790442931022019839236658763534408394485121575839230533845949016401915273681640625 : Int) * 115999992435125898293387468678332631622483250548135994596698797626474376610197826763556027415132432951553852910389496232506659897416881 = (3763139869805360688791986607136698344355790442931022019839236658763534408394485121575839230533845949016401915273681640625 : Int) * 115999992435125898293387468678332631622483250548135994596698797626474376610197826763556027415132432951553852910389496232506659897416881 := rfl
  have hBridge19 : (q11EdgeS002G035082P05LogP5 * (q11EdgeS002G035082P05LogY ^ 2)) = q11EdgeS002G035082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P05LogY ^ 2) 5 q11EdgeS002G035082P05LogP5 q11EdgeS002G035082P05LogP6 q11EdgeS002G035082P05LogP5_exact hBridge19
def q11EdgeS002G035082P05LogPositive : QI := ⟨((927690370345 : Rat) / 1099511627776), ((927690370347 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G035082P05LogPositive_exact : logPos q11EdgeS002G035082P05LogArgument q11EdgeS002G035082P05LogK = q11EdgeS002G035082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G035082P05LogArgument q11EdgeS002G035082P05LogK q11EdgeS002G035082P05LogDown q11EdgeS002G035082P05LogUp q11EdgeS002G035082P05LogY q11EdgeS002G035082P05LogH0 q11EdgeS002G035082P05LogP6 q11EdgeS002G035082P05LogPositive
    q11EdgeS002G035082P05LogDown_exact q11EdgeS002G035082P05LogUp_exact q11EdgeS002G035082P05LogY_exact q11EdgeS002G035082P05LogH0_exact q11EdgeS002G035082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P05LogDown = N3.frac (79887145651) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G035082P05LogUp = N3.frac (1278194330417) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082P05LogY = N3.frac (11167668915) (148606622387) := rfl
  have hBridge7 : q11EdgeS002G035082P05LogH0 = N3.frac (405220970314358741791761607626445665054514418118764930977890217209155463224658159973629817123731303875050011841148) (404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373) := rfl
  have hBridge8 : q11EdgeS002G035082P05LogP6 = N3.frac (3763139869805360688791986607136698344355790442931022019839236658763534408394485121575839230533845949016401915273681640625) (115999992435125898293387468678332631622483250548135994596698797626474376610197826763556027415132432951553852910389496232506659897416881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (79887145651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79887145650 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G035082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (148606622387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148606622386 rfl
  have hInt15 : (0 : Int) * 148606622387 ≤ (11167668915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11167668915 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G035082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11167668915 : Int) * (405220970314358741791761607626445665054514418118764930977890217209155463224658159973629817123731303875050011841148 : Int) * (60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351 : Int) = (4525373633885801898866367508580284185565802447644243897873905131009283520056440594638602928409828791097815061308770437514420 : Int) * 148606622387 * 404457002831531899251861358561893682470215852228591380714408991304523860203126566046485461664585311083073058768373 := rfl
  have hBridge21 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogH0) = N3.frac (4525373633885801898866367508580284185565802447644243897873905131009283520056440594638602928409828791097815061308770437514420) (60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4525373633885801898866367508580284185565802447644243897873905131009283520056440594638602928409828791097815061308770437514420 : Int) * (60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351 : Int) = (9050747267771603797732735017160568371131604895288487795747810262018567040112881189277205856819657582195630122617540875028840 : Int) * 1 * 60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogH0)) = N3.frac (9050747267771603797732735017160568371131604895288487795747810262018567040112881189277205856819657582195630122617540875028840) (60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (115999992435125898293387468678332631622483250548135994596698797626474376610197826763556027415132432951553852910389496232506659897416881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (17238367072701610962489599296958767356302343553439156515754290575654409559042893535219812899398405153228159284349192815715276361838066591486314947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11167668915 : Int) * (3763139869805360688791986607136698344355790442931022019839236658763534408394485121575839230533845949016401915273681640625 : Int) * (17238367072701610962489599296958767356302343553439156515754290575654409559042893535219812899398405153228159284349192815715276361838066591486314947 : Int) = (42025500146822473664585257733616823255994126629774856100139156531401985548160006549652495589870350260229146494348358175614013671875 : Int) * 148606622387 * 115999992435125898293387468678332631622483250548135994596698797626474376610197826763556027415132432951553852910389496232506659897416881 := rfl
  have hBridge31 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogP6) = N3.frac (42025500146822473664585257733616823255994126629774856100139156531401985548160006549652495589870350260229146494348358175614013671875) (17238367072701610962489599296958767356302343553439156515754290575654409559042893535219812899398405153228159284349192815715276361838066591486314947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (148606622387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (11167668915 : Int) * (11167668915 : Int) * (22083928217272409577769 : Int) = (124716828995057277225 : Int) * 148606622387 * 148606622387 := rfl
  have hBridge36 : (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) = N3.frac (124716828995057277225) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G035082P05LogY ^ 2) = (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogY) := pow_two q11EdgeS002G035082P05LogY
  have hBridge38 : (q11EdgeS002G035082P05LogY ^ 2) = N3.frac (124716828995057277225) (22083928217272409577769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 22083928217272409577769 - (124716828995057277225 : Int) * 1) * (22083928217272409577769 : Int) = (21959211388277352300544 : Int) * 1 * 22083928217272409577769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G035082P05LogY ^ 2)) = N3.frac (21959211388277352300544) (22083928217272409577769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (17238367072701610962489599296958767356302343553439156515754290575654409559042893535219812899398405153228159284349192815715276361838066591486314947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22083928217272409577769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17141015077295347625017363633916401684653810102899869951635921714676010619222487944801911300668001793225712641151970134028310101789559677121462272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21959211388277352300544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (42025500146822473664585257733616823255994126629774856100139156531401985548160006549652495589870350260229146494348358175614013671875 : Int) * 22083928217272409577769 * (17141015077295347625017363633916401684653810102899869951635921714676010619222487944801911300668001793225712641151970134028310101789559677121462272 : Int) = (42025500146822473664585257733616823255994126629774856100139156531401985548160006549652495589870350260229146494348358175614013671875 : Int) * 17238367072701610962489599296958767356302343553439156515754290575654409559042893535219812899398405153228159284349192815715276361838066591486314947 * (21959211388277352300544 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogP6) / ((1 : Rat) - (q11EdgeS002G035082P05LogY ^ 2))) = N3.frac (42025500146822473664585257733616823255994126629774856100139156531401985548160006549652495589870350260229146494348358175614013671875) (17141015077295347625017363633916401684653810102899869951635921714676010619222487944801911300668001793225712641151970134028310101789559677121462272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17141015077295347625017363633916401684653810102899869951635921714676010619222487944801911300668001793225712641151970134028310101789559677121462272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8570507538647673812508681816958200842326905051449934975817960857338005309611243972400955650334000896612856320575985067014155050894779838560731136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (42025500146822473664585257733616823255994126629774856100139156531401985548160006549652495589870350260229146494348358175614013671875 : Int) * (8570507538647673812508681816958200842326905051449934975817960857338005309611243972400955650334000896612856320575985067014155050894779838560731136 : Int) = (42025500146822473664585257733616823255994126629774856100139156531401985548160006549652495589870350260229146494348358175614013671875 : Int) * 1 * 17141015077295347625017363633916401684653810102899869951635921714676010619222487944801911300668001793225712641151970134028310101789559677121462272 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogP6) / ((1 : Rat) - (q11EdgeS002G035082P05LogY ^ 2)))) = N3.frac (42025500146822473664585257733616823255994126629774856100139156531401985548160006549652495589870350260229146494348358175614013671875) (8570507538647673812508681816958200842326905051449934975817960857338005309611243972400955650334000896612856320575985067014155050894779838560731136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G035082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G035082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G035082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G035082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1278194330417 : Int) * 68719476736 - (79887145651 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge70 : (q11EdgeS002G035082P05LogUp - q11EdgeS002G035082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278194330416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (79887145651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 68719476736 * (1278194330416 : Int) = (1 : Int) * 1099511627776 * (79887145651 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G035082P05LogUp - q11EdgeS002G035082P05LogDown) / q11EdgeS002G035082P05LogDown) = N3.frac (1) (1278194330416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8570507538647673812508681816958200842326905051449934975817960857338005309611243972400955650334000896612856320575985067014155050894779838560731136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((9050747267771603797732735017160568371131604895288487795747810262018567040112881189277205856819657582195630122617540875028840 : Int) * 8570507538647673812508681816958200842326905051449934975817960857338005309611243972400955650334000896612856320575985067014155050894779838560731136 - (42025500146822473664585257733616823255994126629774856100139156531401985548160006549652495589870350260229146494348358175614013671875 : Int) * 60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351) * (659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472 : Int) = (99373636237431930573766444704966021789240701314465019534239231035325741270801829252555093013090025752909594850111577726050169139004039509121110105 : Int) * 60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351 * 8570507538647673812508681816958200842326905051449934975817960857338005309611243972400955650334000896612856320575985067014155050894779838560731136 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogP6) / ((1 : Rat) - (q11EdgeS002G035082P05LogY ^ 2))))) = N3.frac (99373636237431930573766444704966021789240701314465019534239231035325741270801829252555093013090025752909594850111577726050169139004039509121110105) (659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G035082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (314678707349715654164871454193964703015886158448050018853179448134911732120545285165249626672610315818400352804351258354229897937249206337536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((99373636237431930573766444704966021789240701314465019534239231035325741270801829252555093013090025752909594850111577726050169139004039509121110105 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472) * (314678707349715654164871454193964703015886158448050018853179448134911732120545285165249626672610315818400352804351258354229897937249206337536000000000000000000000 : Int) = (265503701085471670494090489282039773462913128062161816785290850547589044124262831714432016326501583778120249027659843750415103293270604477735764186552779941454637 : Int) * 659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogP6) / ((1 : Rat) - (q11EdgeS002G035082P05LogY ^ 2))))) + ((q11EdgeS002G035082P05LogK : Rat) * L2.lo)) = N3.frac (265503701085471670494090489282039773462913128062161816785290850547589044124262831714432016326501583778120249027659843750415103293270604477735764186552779941454637) (314678707349715654164871454193964703015886158448050018853179448134911732120545285165249626672610315818400352804351258354229897937249206337536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8570507538647673812508681816958200842326905051449934975817960857338005309611243972400955650334000896612856320575985067014155050894779838560731136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((9050747267771603797732735017160568371131604895288487795747810262018567040112881189277205856819657582195630122617540875028840 : Int) * 8570507538647673812508681816958200842326905051449934975817960857338005309611243972400955650334000896612856320575985067014155050894779838560731136 + (42025500146822473664585257733616823255994126629774856100139156531401985548160006549652495589870350260229146494348358175614013671875 : Int) * 60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351) * (659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472 : Int) = (99373636237438402500789055365910367918931678305246442629740216363165162700907665158329509654098672237230434884051653014610298786163084067226578855 : Int) * 60104989091563250728866288718684143838492248526515671718749131260668943818037606717238080490074393775069164031924665709366351 * 8570507538647673812508681816958200842326905051449934975817960857338005309611243972400955650334000896612856320575985067014155050894779838560731136 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogP6) / ((1 : Rat) - (q11EdgeS002G035082P05LogY ^ 2))))) = N3.frac (99373636237438402500789055365910367918931678305246442629740216363165162700907665158329509654098672237230434884051653014610298786163084067226578855) (659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278194330416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((99373636237438402500789055365910367918931678305246442629740216363165162700907665158329509654098672237230434884051653014610298786163084067226578855 : Int) * 1278194330416 + (1 : Int) * 659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472) * (659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472 : Int) = (99373636237954700425738457188702225665338962589126610856481994360892161958493633887892175445595967187531805231793549093920650664478006304082292647 : Int) * 659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472 * 1278194330416 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogP6) / ((1 : Rat) - (q11EdgeS002G035082P05LogY ^ 2))))) + ((q11EdgeS002G035082P05LogUp - q11EdgeS002G035082P05LogDown) / q11EdgeS002G035082P05LogDown)) = N3.frac (99373636237954700425738457188702225665338962589126610856481994360892161958493633887892175445595967187531805231793549093920650664478006304082292647) (659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G035082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (314678707349715654164871454193964703015886158448050018853179448134911732120545285165249626672610315818400352804351258354229897937249206337536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((99373636237954700425738457188702225665338962589126610856481994360892161958493633887892175445595967187531805231793549093920650664478006304082292647 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472) * (314678707349715654164871454193964703015886158448050018853179448134911732120545285165249626672610315818400352804351258354229897937249206337536000000000000000000000 : Int) = (265503701085720946585013770743856596830824194963639331427578073893597376224573056066959686634302833864187965610319417036905387002872158225447552593363014987635923 : Int) * 659929080475870883563168499905781464859171688961644993137982986015026408840065785874873585075718069039189936684350850160089938918898047569176297472 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogP6) / ((1 : Rat) - (q11EdgeS002G035082P05LogY ^ 2))))) + ((q11EdgeS002G035082P05LogUp - q11EdgeS002G035082P05LogDown) / q11EdgeS002G035082P05LogDown)) + ((q11EdgeS002G035082P05LogK : Rat) * L2.hi)) = N3.frac (265503701085720946585013770743856596830824194963639331427578073893597376224573056066959686634302833864187965610319417036905387002872158225447552593363014987635923) (314678707349715654164871454193964703015886158448050018853179448134911732120545285165249626672610315818400352804351258354229897937249206337536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (314678707349715654164871454193964703015886158448050018853179448134911732120545285165249626672610315818400352804351258354229897937249206337536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (927690370345 : Int) * 314678707349715654164871454193964703015886158448050018853179448134911732120545285165249626672610315818400352804351258354229897937249206337536000000000000000000000 ≤ (265503701085471670494090489282039773462913128062161816785290850547589044124262831714432016326501583778120249027659843750415103293270604477735764186552779941454637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95905887037803028618014077116533053476611254118348158160186562578026736096242370154710317883795963321477859946421683000872838340631516798011603566709909133197312 rfl
  have hInt114 : (265503701085471670494090489282039773462913128062161816785290850547589044124262831714432016326501583778120249027659843750415103293270604477735764186552779941454637 : Int) * 1099511627776 < ((927690370345 : Int)+1) * 314678707349715654164871454193964703015886158448050018853179448134911732120545285165249626672610315818400352804351258354229897937249206337536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 218772820311912625546857377077431649539274904329701860692992885556884996024302915010539308788814352496922492857929575353357059596617689539524396433290090866802687 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogP6) / ((1 : Rat) - (q11EdgeS002G035082P05LogY ^ 2))))) + ((q11EdgeS002G035082P05LogK : Rat) * L2.lo))) = N3.frac (927690370345) 1099511627776 := root129_rdn_cert (927690370345 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (314678707349715654164871454193964703015886158448050018853179448134911732120545285165249626672610315818400352804351258354229897937249206337536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((927690370347 : Int)-1) * 314678707349715654164871454193964703015886158448050018853179448134911732120545285165249626672610315818400352804351258354229897937249206337536000000000000000000000 < (265503701085720946585013770743856596830824194963639331427578073893597376224573056066959686634302833864187965610319417036905387002872158225447552593363014987635923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55309140184782753270762874515940044109103839474397444203897614114002696399151525201076124831160806266532986640568256198702981928724016936482823130658211782197247 rfl
  have hInt118 : (265503701085720946585013770743856596830824194963639331427578073893597376224573056066959686634302833864187965610319417036905387002872158225447552593363014987635923 : Int) * 1099511627776 ≤ (927690370347 : Int) * 314678707349715654164871454193964703015886158448050018853179448134911732120545285165249626672610315818400352804351258354229897937249206337536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259369567164932900894108579678024658906782318973652574649281834020909035721393759964173501841449509551867366163783002155526916008525189401053176869341788217802752 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogP6) / ((1 : Rat) - (q11EdgeS002G035082P05LogY ^ 2))))) + ((q11EdgeS002G035082P05LogUp - q11EdgeS002G035082P05LogDown) / q11EdgeS002G035082P05LogDown)) + ((q11EdgeS002G035082P05LogK : Rat) * L2.hi))) = N3.frac (927690370347) 1099511627776 := root129_rup_cert (927690370347 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G035082P05LogPositive.lo = N3.frac (927690370345) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G035082P05LogPositive.hi = N3.frac (927690370347) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (927690370345 : Int) * 1099511627776 = (927690370345 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogP6) / ((1 : Rat) - (q11EdgeS002G035082P05LogY ^ 2))))) + ((q11EdgeS002G035082P05LogK : Rat) * L2.lo))) = q11EdgeS002G035082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (927690370347 : Int) * 1099511627776 = (927690370347 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G035082P05LogY * q11EdgeS002G035082P05LogP6) / ((1 : Rat) - (q11EdgeS002G035082P05LogY ^ 2))))) + ((q11EdgeS002G035082P05LogUp - q11EdgeS002G035082P05LogDown) / q11EdgeS002G035082P05LogDown)) + ((q11EdgeS002G035082P05LogK : Rat) * L2.hi))) = q11EdgeS002G035082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G035082P05LogValue : QI := ⟨((927690370345 : Rat) / 1099511627776), ((927690370347 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G035082P05LogValue_exact : logI q11EdgeS002G035082P05LogArgument = q11EdgeS002G035082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G035082P05LogArgument q11EdgeS002G035082P05LogK q11EdgeS002G035082P05LogPositive q11EdgeS002G035082P05LogValue q11EdgeS002G035082P05LogK_exact q11EdgeS002G035082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P05LogArgument = N3.frac (14761566781561686841819019865500892905719369) (6349001061220553432808116335970010006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6349001061220553432808116335970010006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6349001061220553432808116335970010006249999 rfl
  have hInt7 : (0 : Int) * 6349001061220553432808116335970010006250000 < (14761566781561686841819019865500892905719369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14761566781561686841819019865500892905719368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G035082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P05LogPositive.lo = N3.frac (927690370345) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G035082P05LogPositive.hi = N3.frac (927690370347) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G035082P05LogValue.lo = N3.frac (927690370345) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G035082P05LogValue.hi = N3.frac (927690370347) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (927690370345 : Int) * 1099511627776 = (927690370345 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G035082P05LogPositive.lo = q11EdgeS002G035082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (927690370347 : Int) * 1099511627776 = (927690370347 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G035082P05LogPositive.hi = q11EdgeS002G035082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G035082P05AtanMagnitude : Rat := ((3808280577585406349213 : Rat) / 508493681325000000000)
def q11EdgeS002G035082P05AtanReduced : Rat := ((508493681325000000000 : Rat) / 3808280577585406349213)
def q11EdgeS002G035082P05AtanRatio : Rat := ((-1774305852285406349213 : Rat) / 15741615991666625396852)
def q11EdgeS002G035082P05AtanDown : Rat := ((-30982681779 : Rat) / 274877906944)
def q11EdgeS002G035082P05AtanUp : Rat := ((-123930727115 : Rat) / 1099511627776)
def q11EdgeS002G035082P05AtanIndex : Nat := 1
theorem q11EdgeS002G035082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G035082P05AtanArgument = q11EdgeS002G035082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G035082P05AtanArgument = N3.frac (3808280577585406349213) (508493681325000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (508493681325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508493681324999999999 rfl
  have hInt5 : (0 : Int) * 508493681325000000000 ≤ (3808280577585406349213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3808280577585406349213 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G035082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G035082P05AtanMagnitude = N3.frac (3808280577585406349213) (508493681325000000000) := rfl
  have hInt8 : (508493681325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (508493681325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3808280577585406349213 : Int) * 508493681325000000000 = (3808280577585406349213 : Int) * 508493681325000000000 := rfl
  have hBridge11 : q11EdgeS002G035082P05AtanArgument = q11EdgeS002G035082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G035082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G035082P05AtanMagnitude = q11EdgeS002G035082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G035082P05AtanMagnitude = N3.frac (3808280577585406349213) (508493681325000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (508493681325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508493681324999999999 rfl
  have hInt5 : (1 : Int) * 508493681325000000000 < (3808280577585406349213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3299786896260406349212 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G035082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (508493681325000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3808280577585406349213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3808280577585406349213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 508493681325000000000 * (3808280577585406349213 : Int) = (508493681325000000000 : Int) * 1 * (3808280577585406349213 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G035082P05AtanMagnitude) = N3.frac (508493681325000000000) (3808280577585406349213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G035082P05AtanReduced = N3.frac (508493681325000000000) (3808280577585406349213) := rfl
  have hInt14 : (3808280577585406349213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3808280577585406349213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (508493681325000000000 : Int) * 3808280577585406349213 = (508493681325000000000 : Int) * 3808280577585406349213 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G035082P05AtanMagnitude) = q11EdgeS002G035082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G035082P05AtanIndex_exact : atIdx q11EdgeS002G035082P05AtanReduced = q11EdgeS002G035082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G035082P05AtanReduced = N3.frac (508493681325000000000) (3808280577585406349213) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3808280577585406349213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3808280577585406349212 rfl
  have hInt12 : (1 : Int) * 3808280577585406349213 ≤ (508493681325000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259668873014593650787 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G035082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3808280577585406349213 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3808280577585406349212 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (508493681325000000000 : Int) * 8 < (3 : Int) * 3808280577585406349213 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7356892282156219047638 rfl
  have hBridge25 : q11EdgeS002G035082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G035082P05AtanIndex]
theorem q11EdgeS002G035082P05AtanRatio_exact : (q11EdgeS002G035082P05AtanReduced - (q11EdgeS002G035082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G035082P05AtanReduced * ((q11EdgeS002G035082P05AtanIndex : Rat) / 4)) = q11EdgeS002G035082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G035082P05AtanReduced = N3.frac (508493681325000000000) (3808280577585406349213) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G035082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G035082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G035082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G035082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3808280577585406349213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15233122310341625396852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((508493681325000000000 : Int) * 4 - (1 : Int) * 3808280577585406349213) * (15233122310341625396852 : Int) = (-1774305852285406349213 : Int) * 3808280577585406349213 * 4 := rfl
  have hBridge16 : (q11EdgeS002G035082P05AtanReduced - ((q11EdgeS002G035082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1774305852285406349213) (15233122310341625396852) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3808280577585406349213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3808280577585406349213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (508493681325000000000 : Int) * (1 : Int) * (3808280577585406349213 : Int) = (127123420331250000000 : Int) * 3808280577585406349213 * 4 := rfl
  have hBridge22 : (q11EdgeS002G035082P05AtanReduced * ((q11EdgeS002G035082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (127123420331250000000) (3808280577585406349213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3808280577585406349213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3808280577585406349213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3808280577585406349213 + (127123420331250000000 : Int) * 1) * (3808280577585406349213 : Int) = (3935403997916656349213 : Int) * 1 * 3808280577585406349213 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G035082P05AtanReduced * ((q11EdgeS002G035082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3935403997916656349213) (3808280577585406349213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15233122310341625396852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3808280577585406349213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15741615991666625396852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3935403997916656349213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1774305852285406349213 : Int) * 3808280577585406349213 * (15741615991666625396852 : Int) = (-1774305852285406349213 : Int) * 15233122310341625396852 * (3935403997916656349213 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G035082P05AtanReduced - ((q11EdgeS002G035082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P05AtanReduced * ((q11EdgeS002G035082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1774305852285406349213) (15741615991666625396852) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G035082P05AtanRatio = N3.frac (-1774305852285406349213) (15741615991666625396852) := rfl
  have hInt35 : (15741615991666625396852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (15741615991666625396852 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1774305852285406349213 : Int) * 15741615991666625396852 = (-1774305852285406349213 : Int) * 15741615991666625396852 := rfl
  have hBridge38 : ((q11EdgeS002G035082P05AtanReduced - ((q11EdgeS002G035082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G035082P05AtanReduced * ((q11EdgeS002G035082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G035082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G035082P05AtanDown_exact : rdn q11EdgeS002G035082P05AtanRatio = q11EdgeS002G035082P05AtanDown := by
  have hBridge1 : q11EdgeS002G035082P05AtanRatio = N3.frac (-1774305852285406349213) (15741615991666625396852) := rfl
  have hInt2 : 0 < (15741615991666625396852 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-123930727116 : Int) * 15741615991666625396852 ≤ (-1774305852285406349213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9288137349069290898544 rfl
  have hInt4 : (-1774305852285406349213 : Int) * 1099511627776 < ((-123930727116 : Int)+1) * 15741615991666625396852 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6453478642597334498307 rfl
  have hBridge5 : (rdn q11EdgeS002G035082P05AtanRatio) = N3.frac (-123930727116) 1099511627776 := root129_rdn_cert (-123930727116 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123930727116 : Int) * 274877906944 = (-30982681779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G035082P05AtanRatio) = q11EdgeS002G035082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G035082P05AtanUp_exact : rup q11EdgeS002G035082P05AtanRatio = q11EdgeS002G035082P05AtanUp := by
  have hBridge1 : q11EdgeS002G035082P05AtanRatio = N3.frac (-1774305852285406349213) (15741615991666625396852) := rfl
  have hInt2 : 0 < (15741615991666625396852 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-123930727115 : Int)-1) * 15741615991666625396852 < (-1774305852285406349213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9288137349069290898543 rfl
  have hInt4 : (-1774305852285406349213 : Int) * 1099511627776 ≤ (-123930727115 : Int) * 15741615991666625396852 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6453478642597334498308 rfl
  have hBridge5 : (rup q11EdgeS002G035082P05AtanRatio) = N3.frac (-123930727115) 1099511627776 := root129_rup_cert (-123930727115 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G035082P05AtanUp = N3.frac (-123930727115) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-123930727115 : Int) * 1099511627776 = (-123930727115 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G035082P05AtanRatio) = q11EdgeS002G035082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G035082P05AtanH0 : Rat := ((134875143834308282262638660352685849392428518150082503187334417021530522367299021414686417169943312281434619746783891 : Rat) / (55 * 2 ^ 380))
def q11EdgeS002G035082P05AtanH1 : Rat := ((1779050034008332537694985751991191537470674089309111789668108630184020452861335602348372578287 : Rat) / (165 * 2 ^ 304))
def q11EdgeS002G035082P05AtanH2 : Rat := ((4702312859523870275636075348881547685668958727261020007429955215717091 : Rat) / (55 * 2 ^ 228))
def q11EdgeS002G035082P05AtanH3 : Rat := ((62184814239379323164123762178851209102280623095 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G035082P05AtanH4 : Rat := ((822497161853088550166927 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G035082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G035082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G035082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G035082P05AtanP1 : Rat := ((959926570218778604841 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G035082P05AtanP2 : Rat := ((921459020211987691516677128676174428635281 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G035082P05AtanP3 : Rat := ((884532996869249536459955461141051673497602346090157096809995321 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G035082P05AtanP4 : Rat := ((849086725930036340998978022647293036986751398345571108738189751046184717992117948961 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G035082P05AtanP5 : Rat := ((815060908640311854078485235645383264781171077313823030633097398492016665598400482539858389478402025520201 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G035082P05AtanP6 : Rat := ((782398622550495810268666032775159469265905425720617254843493262776248183991259596066970050068977944062453000485988052041893041 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G035082P05AtanH6_exact : hsum (-q11EdgeS002G035082P05AtanDown ^ 2) 6 0 = q11EdgeS002G035082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30982681779 : Int) * (-30982681779 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05AtanDown ^ 2) = (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) := pow_two q11EdgeS002G035082P05AtanDown
  have hBridge8 : (q11EdgeS002G035082P05AtanDown ^ 2) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P05AtanDown ^ 2)) = N3.frac (-959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G035082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G035082P05AtanH5_exact : hsum (-q11EdgeS002G035082P05AtanDown ^ 2) 5 1 = q11EdgeS002G035082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30982681779 : Int) * (-30982681779 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05AtanDown ^ 2) = (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) := pow_two q11EdgeS002G035082P05AtanDown
  have hBridge8 : (q11EdgeS002G035082P05AtanDown ^ 2) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P05AtanDown ^ 2)) = N3.frac (-959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-959926570218778604841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH6)) = q11EdgeS002G035082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P05AtanDown ^ 2) 5 0 q11EdgeS002G035082P05AtanH6 q11EdgeS002G035082P05AtanH5 q11EdgeS002G035082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6704e7db1397d702 : q11EdgeS002G035082P05AtanH4 = N3.frac (822497161853088550166927) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanH4_exact : hsum (-q11EdgeS002G035082P05AtanDown ^ 2) 4 2 = q11EdgeS002G035082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30982681779 : Int) * (-30982681779 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05AtanDown ^ 2) = (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) := pow_two q11EdgeS002G035082P05AtanDown
  have hBridge8 : (q11EdgeS002G035082P05AtanDown ^ 2) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P05AtanDown ^ 2)) = N3.frac (-959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P05AtanH4 = N3.frac (822497161853088550166927) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6704e7db1397d702
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-959926570218778604841 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-959926570218778604841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH5) = N3.frac (-959926570218778604841) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-959926570218778604841 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822497161853088550166927 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH5)) = N3.frac (822497161853088550166927) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822497161853088550166927 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822497161853088550166927 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH5)) = q11EdgeS002G035082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P05AtanDown ^ 2) 4 1 q11EdgeS002G035082P05AtanH5 q11EdgeS002G035082P05AtanH4 q11EdgeS002G035082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8159242509afe59b : q11EdgeS002G035082P05AtanH3 = N3.frac (62184814239379323164123762178851209102280623095) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanH3_exact : hsum (-q11EdgeS002G035082P05AtanDown ^ 2) 3 3 = q11EdgeS002G035082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30982681779 : Int) * (-30982681779 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05AtanDown ^ 2) = (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) := pow_two q11EdgeS002G035082P05AtanDown
  have hBridge8 : (q11EdgeS002G035082P05AtanDown ^ 2) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P05AtanDown ^ 2)) = N3.frac (-959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P05AtanH3 = N3.frac (62184814239379323164123762178851209102280623095) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8159242509afe59b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P05AtanH4 = N3.frac (822497161853088550166927) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6704e7db1397d702
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-959926570218778604841 : Int) * (822497161853088550166927 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-87726319954701657491545782418082414080032623 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH4) = N3.frac (-87726319954701657491545782418082414080032623) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-87726319954701657491545782418082414080032623 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62184814239379323164123762178851209102280623095 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH4)) = N3.frac (62184814239379323164123762178851209102280623095) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62184814239379323164123762178851209102280623095 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62184814239379323164123762178851209102280623095 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH4)) = q11EdgeS002G035082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P05AtanDown ^ 2) 3 2 q11EdgeS002G035082P05AtanH4 q11EdgeS002G035082P05AtanH3 q11EdgeS002G035082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cf1bd92cf73800b4 : q11EdgeS002G035082P05AtanH2 = N3.frac (4702312859523870275636075348881547685668958727261020007429955215717091) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanH2_exact : hsum (-q11EdgeS002G035082P05AtanDown ^ 2) 2 4 = q11EdgeS002G035082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30982681779 : Int) * (-30982681779 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05AtanDown ^ 2) = (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) := pow_two q11EdgeS002G035082P05AtanDown
  have hBridge8 : (q11EdgeS002G035082P05AtanDown ^ 2) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P05AtanDown ^ 2)) = N3.frac (-959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P05AtanH2 = N3.frac (4702312859523870275636075348881547685668958727261020007429955215717091) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cf1bd92cf73800b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P05AtanH3 = N3.frac (62184814239379323164123762178851209102280623095) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8159242509afe59b
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-959926570218778604841 : Int) * (62184814239379323164123762178851209102280623095 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-8527550778928465645063861286781462578235738221224149848856037628985 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH3) = N3.frac (-8527550778928465645063861286781462578235738221224149848856037628985) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-8527550778928465645063861286781462578235738221224149848856037628985 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4702312859523870275636075348881547685668958727261020007429955215717091 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH3)) = N3.frac (4702312859523870275636075348881547685668958727261020007429955215717091) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4702312859523870275636075348881547685668958727261020007429955215717091 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4702312859523870275636075348881547685668958727261020007429955215717091 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH3)) = q11EdgeS002G035082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P05AtanDown ^ 2) 2 3 q11EdgeS002G035082P05AtanH3 q11EdgeS002G035082P05AtanH2 q11EdgeS002G035082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_825eeb66ee89996a : q11EdgeS002G035082P05AtanH1 = N3.frac (1779050034008332537694985751991191537470674089309111789668108630184020452861335602348372578287) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanH1_exact : hsum (-q11EdgeS002G035082P05AtanDown ^ 2) 1 5 = q11EdgeS002G035082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30982681779 : Int) * (-30982681779 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05AtanDown ^ 2) = (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) := pow_two q11EdgeS002G035082P05AtanDown
  have hBridge8 : (q11EdgeS002G035082P05AtanDown ^ 2) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P05AtanDown ^ 2)) = N3.frac (-959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P05AtanH1 = N3.frac (1779050034008332537694985751991191537470674089309111789668108630184020452861335602348372578287) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_825eeb66ee89996a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P05AtanH2 = N3.frac (4702312859523870275636075348881547685668958727261020007429955215717091) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_cf1bd92cf73800b4
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-959926570218778604841 : Int) * (4702312859523870275636075348881547685668958727261020007429955215717091 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-4513875055338406073748817936353748084872699038970703630564988415945030310133566364339037531 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH2) = N3.frac (-4513875055338406073748817936353748084872699038970703630564988415945030310133566364339037531) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-4513875055338406073748817936353748084872699038970703630564988415945030310133566364339037531 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1779050034008332537694985751991191537470674089309111789668108630184020452861335602348372578287 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH2)) = N3.frac (1779050034008332537694985751991191537470674089309111789668108630184020452861335602348372578287) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1779050034008332537694985751991191537470674089309111789668108630184020452861335602348372578287 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1779050034008332537694985751991191537470674089309111789668108630184020452861335602348372578287 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH2)) = q11EdgeS002G035082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P05AtanDown ^ 2) 1 4 q11EdgeS002G035082P05AtanH2 q11EdgeS002G035082P05AtanH1 q11EdgeS002G035082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_872ad1bbb4df68b9 : q11EdgeS002G035082P05AtanH0 = N3.frac (134875143834308282262638660352685849392428518150082503187334417021530522367299021414686417169943312281434619746783891) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanH0_exact : hsum (-q11EdgeS002G035082P05AtanDown ^ 2) 0 6 = q11EdgeS002G035082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-30982681779 : Int) * (-30982681779 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G035082P05AtanDown ^ 2) = (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) := pow_two q11EdgeS002G035082P05AtanDown
  have hBridge8 : (q11EdgeS002G035082P05AtanDown ^ 2) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G035082P05AtanDown ^ 2)) = N3.frac (-959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G035082P05AtanH0 = N3.frac (134875143834308282262638660352685849392428518150082503187334417021530522367299021414686417169943312281434619746783891) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_872ad1bbb4df68b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G035082P05AtanH1 = N3.frac (1779050034008332537694985751991191537470674089309111789668108630184020452861335602348372578287) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_825eeb66ee89996a
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-959926570218778604841 : Int) * (1779050034008332537694985751991191537470674089309111789668108630184020452861335602348372578287 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-569252465797740029570539991557823062533085592142469733737841555564146222222640062050123081223585233838163969895789 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH1) = N3.frac (-569252465797740029570539991557823062533085592142469733737841555564146222222640062050123081223585233838163969895789) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-569252465797740029570539991557823062533085592142469733737841555564146222222640062050123081223585233838163969895789 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (134875143834308282262638660352685849392428518150082503187334417021530522367299021414686417169943312281434619746783891 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH1)) = N3.frac (134875143834308282262638660352685849392428518150082503187334417021530522367299021414686417169943312281434619746783891) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (134875143834308282262638660352685849392428518150082503187334417021530522367299021414686417169943312281434619746783891 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (134875143834308282262638660352685849392428518150082503187334417021530522367299021414686417169943312281434619746783891 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G035082P05AtanDown ^ 2)) * q11EdgeS002G035082P05AtanH1)) = q11EdgeS002G035082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G035082P05AtanDown ^ 2) 0 5 q11EdgeS002G035082P05AtanH1 q11EdgeS002G035082P05AtanH0 q11EdgeS002G035082P05AtanH1_exact hBridge33
theorem q11EdgeS002G035082P05AtanP0_exact : (q11EdgeS002G035082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G035082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G035082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G035082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_03d567c509229dca : q11EdgeS002G035082P05AtanP1 = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanP1_exact : (q11EdgeS002G035082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G035082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G035082P05AtanP1 = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_03d567c509229dca
  have hBridge2 : q11EdgeS002G035082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30982681779 : Int) * (-30982681779 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P05AtanDown ^ 2) = (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) := pow_two q11EdgeS002G035082P05AtanDown
  have hBridge10 : (q11EdgeS002G035082P05AtanDown ^ 2) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (959926570218778604841 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P05AtanP0 * (q11EdgeS002G035082P05AtanDown ^ 2)) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (959926570218778604841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (959926570218778604841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P05AtanP0 * (q11EdgeS002G035082P05AtanDown ^ 2)) = q11EdgeS002G035082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P05AtanDown ^ 2) 0 q11EdgeS002G035082P05AtanP0 q11EdgeS002G035082P05AtanP1 q11EdgeS002G035082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_749560ad0460c5e1 : q11EdgeS002G035082P05AtanP2 = N3.frac (921459020211987691516677128676174428635281) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanP2_exact : (q11EdgeS002G035082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G035082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G035082P05AtanP2 = N3.frac (921459020211987691516677128676174428635281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_749560ad0460c5e1
  have hBridge2 : q11EdgeS002G035082P05AtanP1 = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_03d567c509229dca
  have hBridge3 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30982681779 : Int) * (-30982681779 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P05AtanDown ^ 2) = (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) := pow_two q11EdgeS002G035082P05AtanDown
  have hBridge10 : (q11EdgeS002G035082P05AtanDown ^ 2) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (959926570218778604841 : Int) * (959926570218778604841 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (921459020211987691516677128676174428635281 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P05AtanP1 * (q11EdgeS002G035082P05AtanDown ^ 2)) = N3.frac (921459020211987691516677128676174428635281) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (921459020211987691516677128676174428635281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (921459020211987691516677128676174428635281 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P05AtanP1 * (q11EdgeS002G035082P05AtanDown ^ 2)) = q11EdgeS002G035082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P05AtanDown ^ 2) 1 q11EdgeS002G035082P05AtanP1 q11EdgeS002G035082P05AtanP2 q11EdgeS002G035082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_90426a273648487e : q11EdgeS002G035082P05AtanP3 = N3.frac (884532996869249536459955461141051673497602346090157096809995321) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanP3_exact : (q11EdgeS002G035082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G035082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G035082P05AtanP3 = N3.frac (884532996869249536459955461141051673497602346090157096809995321) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_90426a273648487e
  have hBridge2 : q11EdgeS002G035082P05AtanP2 = N3.frac (921459020211987691516677128676174428635281) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_749560ad0460c5e1
  have hBridge3 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30982681779 : Int) * (-30982681779 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P05AtanDown ^ 2) = (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) := pow_two q11EdgeS002G035082P05AtanDown
  have hBridge10 : (q11EdgeS002G035082P05AtanDown ^ 2) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (921459020211987691516677128676174428635281 : Int) * (959926570218778604841 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (884532996869249536459955461141051673497602346090157096809995321 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P05AtanP2 * (q11EdgeS002G035082P05AtanDown ^ 2)) = N3.frac (884532996869249536459955461141051673497602346090157096809995321) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (884532996869249536459955461141051673497602346090157096809995321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (884532996869249536459955461141051673497602346090157096809995321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P05AtanP2 * (q11EdgeS002G035082P05AtanDown ^ 2)) = q11EdgeS002G035082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P05AtanDown ^ 2) 2 q11EdgeS002G035082P05AtanP2 q11EdgeS002G035082P05AtanP3 q11EdgeS002G035082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7336b1b5dafb2f7b : q11EdgeS002G035082P05AtanP4 = N3.frac (849086725930036340998978022647293036986751398345571108738189751046184717992117948961) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanP4_exact : (q11EdgeS002G035082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G035082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G035082P05AtanP4 = N3.frac (849086725930036340998978022647293036986751398345571108738189751046184717992117948961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7336b1b5dafb2f7b
  have hBridge2 : q11EdgeS002G035082P05AtanP3 = N3.frac (884532996869249536459955461141051673497602346090157096809995321) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_90426a273648487e
  have hBridge3 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30982681779 : Int) * (-30982681779 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P05AtanDown ^ 2) = (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) := pow_two q11EdgeS002G035082P05AtanDown
  have hBridge10 : (q11EdgeS002G035082P05AtanDown ^ 2) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (884532996869249536459955461141051673497602346090157096809995321 : Int) * (959926570218778604841 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (849086725930036340998978022647293036986751398345571108738189751046184717992117948961 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P05AtanP3 * (q11EdgeS002G035082P05AtanDown ^ 2)) = N3.frac (849086725930036340998978022647293036986751398345571108738189751046184717992117948961) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (849086725930036340998978022647293036986751398345571108738189751046184717992117948961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (849086725930036340998978022647293036986751398345571108738189751046184717992117948961 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P05AtanP3 * (q11EdgeS002G035082P05AtanDown ^ 2)) = q11EdgeS002G035082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P05AtanDown ^ 2) 3 q11EdgeS002G035082P05AtanP3 q11EdgeS002G035082P05AtanP4 q11EdgeS002G035082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f6a3cb10991189b1 : q11EdgeS002G035082P05AtanP5 = N3.frac (815060908640311854078485235645383264781171077313823030633097398492016665598400482539858389478402025520201) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanP5_exact : (q11EdgeS002G035082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G035082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G035082P05AtanP5 = N3.frac (815060908640311854078485235645383264781171077313823030633097398492016665598400482539858389478402025520201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f6a3cb10991189b1
  have hBridge2 : q11EdgeS002G035082P05AtanP4 = N3.frac (849086725930036340998978022647293036986751398345571108738189751046184717992117948961) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7336b1b5dafb2f7b
  have hBridge3 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30982681779 : Int) * (-30982681779 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P05AtanDown ^ 2) = (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) := pow_two q11EdgeS002G035082P05AtanDown
  have hBridge10 : (q11EdgeS002G035082P05AtanDown ^ 2) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (849086725930036340998978022647293036986751398345571108738189751046184717992117948961 : Int) * (959926570218778604841 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (815060908640311854078485235645383264781171077313823030633097398492016665598400482539858389478402025520201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P05AtanP4 * (q11EdgeS002G035082P05AtanDown ^ 2)) = N3.frac (815060908640311854078485235645383264781171077313823030633097398492016665598400482539858389478402025520201) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (815060908640311854078485235645383264781171077313823030633097398492016665598400482539858389478402025520201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (815060908640311854078485235645383264781171077313823030633097398492016665598400482539858389478402025520201 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P05AtanP4 * (q11EdgeS002G035082P05AtanDown ^ 2)) = q11EdgeS002G035082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P05AtanDown ^ 2) 4 q11EdgeS002G035082P05AtanP4 q11EdgeS002G035082P05AtanP5 q11EdgeS002G035082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b84792fb2fc04713 : q11EdgeS002G035082P05AtanP6 = N3.frac (782398622550495810268666032775159469265905425720617254843493262776248183991259596066970050068977944062453000485988052041893041) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanP6_exact : (q11EdgeS002G035082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G035082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G035082P05AtanP6 = N3.frac (782398622550495810268666032775159469265905425720617254843493262776248183991259596066970050068977944062453000485988052041893041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b84792fb2fc04713
  have hBridge2 : q11EdgeS002G035082P05AtanP5 = N3.frac (815060908640311854078485235645383264781171077313823030633097398492016665598400482539858389478402025520201) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f6a3cb10991189b1
  have hBridge3 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-30982681779 : Int) * (-30982681779 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (959926570218778604841 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G035082P05AtanDown ^ 2) = (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanDown) := pow_two q11EdgeS002G035082P05AtanDown
  have hBridge10 : (q11EdgeS002G035082P05AtanDown ^ 2) = N3.frac (959926570218778604841) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (815060908640311854078485235645383264781171077313823030633097398492016665598400482539858389478402025520201 : Int) * (959926570218778604841 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (782398622550495810268666032775159469265905425720617254843493262776248183991259596066970050068977944062453000485988052041893041 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G035082P05AtanP5 * (q11EdgeS002G035082P05AtanDown ^ 2)) = N3.frac (782398622550495810268666032775159469265905425720617254843493262776248183991259596066970050068977944062453000485988052041893041) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (782398622550495810268666032775159469265905425720617254843493262776248183991259596066970050068977944062453000485988052041893041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (782398622550495810268666032775159469265905425720617254843493262776248183991259596066970050068977944062453000485988052041893041 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G035082P05AtanP5 * (q11EdgeS002G035082P05AtanDown ^ 2)) = q11EdgeS002G035082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G035082P05AtanDown ^ 2) 5 q11EdgeS002G035082P05AtanP5 q11EdgeS002G035082P05AtanP6 q11EdgeS002G035082P05AtanP5_exact hBridge19
def q11EdgeS002G035082P05AtanSeries : QI := ⟨((-4104629386006150081974060135153595501179697403666682428288373416198977682909497081202621660058649889295014191564006880488016856174653110756426392032997 : Rat) / (715 * 2 ^ 494)), ((-4104629385970223453120144069886753491310029409664512950983986487082206716591965065786498508887187855380611178333474156679531994854285460426634649381147 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS002G035082P05AtanShifted : QI := ⟨((462934345947092549698169340930699923782759298708874117128894961500589695974160131698592076873296356918156501361544573424295787071481913639548740589291779760567742507 : Rat) / (68187713623046875 * 2 ^ 494)), ((462934345950518780026448443891479250200470099002859593228073993333575163427883019397912025135022639133282165057446410279213788787031651633399824414193086556740390869 : Rat) / (68187713623046875 * 2 ^ 494))⟩
def q11EdgeS002G035082P05AtanPositive : QI := ⟨((5015341086158485415214535591939500640312910462064121411562528779307374313421748083058218168133446609244492473258033755356149948827286862853488219991030495003212116011 : Rat) / (68187713623046875 * 2 ^ 494)), ((5015341086161911645560252587193060704585604403133904652572725371077902393163473292836695466342486425978258909326516816893718546290897583154919345242577826205587869653 : Rat) / (68187713623046875 * 2 ^ 494))⟩
def q11EdgeS002G035082P05AtanValue : QI := ⟨((790580901193 : Rat) / 549755813888), ((395290450597 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b50812e38536d90e : q11EdgeS002G035082P05AtanSeries.lo = N3.frac (-4104629386006150081974060135153595501179697403666682428288373416198977682909497081202621660058649889295014191564006880488016856174653110756426392032997) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b484772084655868 : q11EdgeS002G035082P05AtanSeries.hi = N3.frac (-4104629385970223453120144069886753491310029409664512950983986487082206716591965065786498508887187855380611178333474156679531994854285460426634649381147) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanSeries_exact : atser q11EdgeS002G035082P05AtanRatio = q11EdgeS002G035082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G035082P05AtanRatio q11EdgeS002G035082P05AtanDown q11EdgeS002G035082P05AtanUp q11EdgeS002G035082P05AtanH0 q11EdgeS002G035082P05AtanP6 q11EdgeS002G035082P05AtanSeries
    q11EdgeS002G035082P05AtanDown_exact q11EdgeS002G035082P05AtanUp_exact q11EdgeS002G035082P05AtanH0_exact q11EdgeS002G035082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P05AtanDown = N3.frac (-30982681779) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G035082P05AtanUp = N3.frac (-123930727115) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G035082P05AtanH0 = N3.frac (134875143834308282262638660352685849392428518150082503187334417021530522367299021414686417169943312281434619746783891) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_872ad1bbb4df68b9
  have hBridge7 : q11EdgeS002G035082P05AtanP6 = N3.frac (782398622550495810268666032775159469265905425720617254843493262776248183991259596066970050068977944062453000485988052041893041) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b84792fb2fc04713
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-30982681779 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30982681778 rfl
  have hBridge11 : q11EdgeS002G035082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (-30982681779 : Int) * (134875143834308282262638660352685849392428518150082503187334417021530522367299021414686417169943312281434619746783891 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (-4178793661315227411927443714570129579681933269848531958848935465832561166041667336229335660249995407884911313208474853536422089 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanH0) = N3.frac (-4178793661315227411927443714570129579681933269848531958848935465832561166041667336229335660249995407884911313208474853536422089) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G035082P05AtanDown) = N3.frac (30982681779) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-30982681779) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (30982681779 : Int) * (782398622550495810268666032775159469265905425720617254843493262776248183991259596066970050068977944062453000485988052041893041 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (24240807546809945048226840188299150092244078539411406166272498209326923564127838182323013034010840640656643816201100164810063266057599939 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G035082P05AtanDown) * q11EdgeS002G035082P05AtanP6) = N3.frac (24240807546809945048226840188299150092244078539411406166272498209326923564127838182323013034010840640656643816201100164810063266057599939) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (24240807546809945048226840188299150092244078539411406166272498209326923564127838182323013034010840640656643816201100164810063266057599939 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (24240807546809945048226840188299150092244078539411406166272498209326923564127838182323013034010840640656643816201100164810063266057599939 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G035082P05AtanDown) * q11EdgeS002G035082P05AtanP6) / (13 : Rat)) = N3.frac (24240807546809945048226840188299150092244078539411406166272498209326923564127838182323013034010840640656643816201100164810063266057599939) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt33 : ((-4178793661315227411927443714570129579681933269848531958848935465832561166041667336229335660249995407884911313208474853536422089 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (24240807546809945048226840188299150092244078539411406166272498209326923564127838182323013034010840640656643816201100164810063266057599939 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (-4104629386006150081974060135153595501179697403666682428288373416198977682909497081202621660058649889295014191564006880488016856174653110756426392032997 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanH0) - (((-q11EdgeS002G035082P05AtanDown) * q11EdgeS002G035082P05AtanP6) / (13 : Rat))) = N3.frac (-4104629386006150081974060135153595501179697403666682428288373416198977682909497081202621660058649889295014191564006880488016856174653110756426392032997) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt38 : ((-4178793661315227411927443714570129579681933269848531958848935465832561166041667336229335660249995407884911313208474853536422089 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (24240807546809945048226840188299150092244078539411406166272498209326923564127838182323013034010840640656643816201100164810063266057599939 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (-4104629386003483593143911041198290548758984497156535579649038161520687708106471119610567597858594357861272999093534649668234735156524003797160056039707 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanH0) + (((-q11EdgeS002G035082P05AtanDown) * q11EdgeS002G035082P05AtanP6) / (13 : Rat))) = N3.frac (-4104629386003483593143911041198290548758984497156535579649038161520687708106471119610567597858594357861272999093534649668234735156524003797160056039707) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-123930727115 : Int) * 274877906944 - (-30982681779 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G035082P05AtanUp - q11EdgeS002G035082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt48 : ((-4104629386003483593143911041198290548758984497156535579649038161520687708106471119610567597858594357861272999093534649668234735156524003797160056039707 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (-4104629385970223453120144069886753491310029409664512950983986487082206716591965065786498508887187855380611178333474156679531994854285460426634649381147 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanH0) + (((-q11EdgeS002G035082P05AtanDown) * q11EdgeS002G035082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P05AtanUp - q11EdgeS002G035082P05AtanDown)) = N3.frac (-4104629385970223453120144069886753491310029409664512950983986487082206716591965065786498508887187855380611178333474156679531994854285460426634649381147) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G035082P05AtanSeries.lo = N3.frac (-4104629386006150081974060135153595501179697403666682428288373416198977682909497081202621660058649889295014191564006880488016856174653110756426392032997) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b50812e38536d90e
  have hBridge53 : q11EdgeS002G035082P05AtanSeries.hi = N3.frac (-4104629385970223453120144069886753491310029409664512950983986487082206716591965065786498508887187855380611178333474156679531994854285460426634649381147) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b484772084655868
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt56 : (-4104629386006150081974060135153595501179697403666682428288373416198977682909497081202621660058649889295014191564006880488016856174653110756426392032997 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (-4104629386006150081974060135153595501179697403666682428288373416198977682909497081202621660058649889295014191564006880488016856174653110756426392032997 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanH0) - (((-q11EdgeS002G035082P05AtanDown) * q11EdgeS002G035082P05AtanP6) / (13 : Rat))) = q11EdgeS002G035082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt60 : (-4104629385970223453120144069886753491310029409664512950983986487082206716591965065786498508887187855380611178333474156679531994854285460426634649381147 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (-4104629385970223453120144069886753491310029409664512950983986487082206716591965065786498508887187855380611178333474156679531994854285460426634649381147 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G035082P05AtanDown * q11EdgeS002G035082P05AtanH0) + (((-q11EdgeS002G035082P05AtanDown) * q11EdgeS002G035082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G035082P05AtanUp - q11EdgeS002G035082P05AtanDown)) = q11EdgeS002G035082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_1d50ab231cb49cfb : q11EdgeS002G035082P05AtanShifted.lo = N3.frac (462934345947092549698169340930699923782759298708874117128894961500589695974160131698592076873296356918156501361544573424295787071481913639548740589291779760567742507) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_83614c9d59fd2b9f : q11EdgeS002G035082P05AtanShifted.hi = N3.frac (462934345950518780026448443891479250200470099002859593228073993333575163427883019397912025135022639133282165057446410279213788787031651633399824414193086556740390869) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanShifted_exact : atanS q11EdgeS002G035082P05AtanReduced = q11EdgeS002G035082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G035082P05AtanReduced q11EdgeS002G035082P05AtanRatio q11EdgeS002G035082P05AtanIndex q11EdgeS002G035082P05AtanSeries q11EdgeS002G035082P05AtanShifted
    q11EdgeS002G035082P05AtanIndex_exact q11EdgeS002G035082P05AtanRatio_exact q11EdgeS002G035082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G035082P05AtanSeries.lo = N3.frac (-4104629386006150081974060135153595501179697403666682428288373416198977682909497081202621660058649889295014191564006880488016856174653110756426392032997) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b50812e38536d90e
  have hBridge9 : q11EdgeS002G035082P05AtanSeries.hi = N3.frac (-4104629385970223453120144069886753491310029409664512950983986487082206716591965065786498508887187855380611178333474156679531994854285460426634649381147) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b484772084655868
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt12 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt13 : ((244978663126864154172 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (-4104629386006150081974060135153595501179697403666682428288373416198977682909497081202621660058649889295014191564006880488016856174653110756426392032997 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (462934345947092549698169340930699923782759298708874117128894961500589695974160131698592076873296356918156501361544573424295787071481913639548740589291779760567742507 : Int) * 1000000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G035082P05AtanSeries.lo) = N3.frac (462934345947092549698169340930699923782759298708874117128894961500589695974160131698592076873296356918156501361544573424295787071481913639548740589291779760567742507) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt17 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt18 : ((244978663126864154174 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (-4104629385970223453120144069886753491310029409664512950983986487082206716591965065786498508887187855380611178333474156679531994854285460426634649381147 : Int) * 1000000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (462934345950518780026448443891479250200470099002859593228073993333575163427883019397912025135022639133282165057446410279213788787031651633399824414193086556740390869 : Int) * 1000000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G035082P05AtanSeries.hi) = N3.frac (462934345950518780026448443891479250200470099002859593228073993333575163427883019397912025135022639133282165057446410279213788787031651633399824414193086556740390869) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G035082P05AtanShifted.lo = N3.frac (462934345947092549698169340930699923782759298708874117128894961500589695974160131698592076873296356918156501361544573424295787071481913639548740589291779760567742507) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d50ab231cb49cfb
  have hBridge21 : q11EdgeS002G035082P05AtanShifted.hi = N3.frac (462934345950518780026448443891479250200470099002859593228073993333575163427883019397912025135022639133282165057446410279213788787031651633399824414193086556740390869) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_83614c9d59fd2b9f
  have hInt22 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt23 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt24 : (462934345947092549698169340930699923782759298708874117128894961500589695974160131698592076873296356918156501361544573424295787071481913639548740589291779760567742507 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (462934345947092549698169340930699923782759298708874117128894961500589695974160131698592076873296356918156501361544573424295787071481913639548740589291779760567742507 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G035082P05AtanSeries.lo) = q11EdgeS002G035082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt27 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt28 : (462934345950518780026448443891479250200470099002859593228073993333575163427883019397912025135022639133282165057446410279213788787031651633399824414193086556740390869 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (462934345950518780026448443891479250200470099002859593228073993333575163427883019397912025135022639133282165057446410279213788787031651633399824414193086556740390869 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G035082P05AtanSeries.hi) = q11EdgeS002G035082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G035082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_019d3b477a4ebcdb : q11EdgeS002G035082P05AtanPositive.lo = N3.frac (5015341086158485415214535591939500640312910462064121411562528779307374313421748083058218168133446609244492473258033755356149948827286862853488219991030495003212116011) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4ebd9e5b7fd85b0a : q11EdgeS002G035082P05AtanPositive.hi = N3.frac (5015341086161911645560252587193060704585604403133904652572725371077902393163473292836695466342486425978258909326516816893718546290897583154919345242577826205587869653) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G035082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G035082P05AtanPositive_exact : atanP q11EdgeS002G035082P05AtanMagnitude = q11EdgeS002G035082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G035082P05AtanMagnitude q11EdgeS002G035082P05AtanReduced q11EdgeS002G035082P05AtanShifted q11EdgeS002G035082P05AtanPositive
    q11EdgeS002G035082P05AtanReduced_exact q11EdgeS002G035082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P05AtanMagnitude = N3.frac (3808280577585406349213) (508493681325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (508493681325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508493681324999999999 rfl
  have hInt7 : (1 : Int) * 508493681325000000000 < (3808280577585406349213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3299786896260406349212 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G035082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G035082P05AtanShifted.lo = N3.frac (462934345947092549698169340930699923782759298708874117128894961500589695974160131698592076873296356918156501361544573424295787071481913639548740589291779760567742507) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d50ab231cb49cfb
  have hBridge24 : q11EdgeS002G035082P05AtanShifted.hi = N3.frac (462934345950518780026448443891479250200470099002859593228073993333575163427883019397912025135022639133282165057446410279213788787031651633399824414193086556740390869) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_83614c9d59fd2b9f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt32 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt33 : ((157079632679489661923 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) - (462934345950518780026448443891479250200470099002859593228073993333575163427883019397912025135022639133282165057446410279213788787031651633399824414193086556740390869 : Int) * 100000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (5015341086158485415214535591939500640312910462064121411562528779307374313421748083058218168133446609244492473258033755356149948827286862853488219991030495003212116011 : Int) * 100000000000000000000 * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P05AtanShifted.hi) = N3.frac (5015341086158485415214535591939500640312910462064121411562528779307374313421748083058218168133446609244492473258033755356149948827286862853488219991030495003212116011) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt42 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt43 : ((314159265358979323847 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) - (462934345947092549698169340930699923782759298708874117128894961500589695974160131698592076873296356918156501361544573424295787071481913639548740589291779760567742507 : Int) * 200000000000000000000) * (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) = (5015341086161911645560252587193060704585604403133904652572725371077902393163473292836695466342486425978258909326516816893718546290897583154919345242577826205587869653 : Int) * 200000000000000000000 * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P05AtanShifted.lo) = N3.frac (5015341086161911645560252587193060704585604403133904652572725371077902393163473292836695466342486425978258909326516816893718546290897583154919345242577826205587869653) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G035082P05AtanPositive.lo = N3.frac (5015341086158485415214535591939500640312910462064121411562528779307374313421748083058218168133446609244492473258033755356149948827286862853488219991030495003212116011) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_019d3b477a4ebcdb
  have hBridge46 : q11EdgeS002G035082P05AtanPositive.hi = N3.frac (5015341086161911645560252587193060704585604403133904652572725371077902393163473292836695466342486425978258909326516816893718546290897583154919345242577826205587869653) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4ebd9e5b7fd85b0a
  have hInt47 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt48 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt49 : (5015341086158485415214535591939500640312910462064121411562528779307374313421748083058218168133446609244492473258033755356149948827286862853488219991030495003212116011 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (5015341086158485415214535591939500640312910462064121411562528779307374313421748083058218168133446609244492473258033755356149948827286862853488219991030495003212116011 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G035082P05AtanShifted.hi) = q11EdgeS002G035082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt52 : (((68187713623046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt53 : (5015341086161911645560252587193060704585604403133904652572725371077902393163473292836695466342486425978258909326516816893718546290897583154919345242577826205587869653 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) = (5015341086161911645560252587193060704585604403133904652572725371077902393163473292836695466342486425978258909326516816893718546290897583154919345242577826205587869653 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G035082P05AtanShifted.lo) = q11EdgeS002G035082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G035082P05AtanValue_exact : atanI q11EdgeS002G035082P05AtanArgument = q11EdgeS002G035082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G035082P05AtanArgument q11EdgeS002G035082P05AtanMagnitude q11EdgeS002G035082P05AtanPositive q11EdgeS002G035082P05AtanValue
    q11EdgeS002G035082P05AtanMagnitude_exact q11EdgeS002G035082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P05AtanArgument = N3.frac (3808280577585406349213) (508493681325000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (508493681325000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 508493681324999999999 rfl
  have hInt7 : (0 : Int) * 508493681325000000000 ≤ (3808280577585406349213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3808280577585406349213 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G035082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G035082P05AtanPositive.lo = N3.frac (5015341086158485415214535591939500640312910462064121411562528779307374313421748083058218168133446609244492473258033755356149948827286862853488219991030495003212116011) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_019d3b477a4ebcdb
  have hBridge10 : q11EdgeS002G035082P05AtanPositive.hi = N3.frac (5015341086161911645560252587193060704585604403133904652572725371077902393163473292836695466342486425978258909326516816893718546290897583154919345242577826205587869653) (((68187713623046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4ebd9e5b7fd85b0a
  have hInt11 : 0 < ((68187713623046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt12 : (1581161802386 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) ≤ (5015341086158485415214535591939500640312910462064121411562528779307374313421748083058218168133446609244492473258033755356149948827286862853488219991030495003212116011 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 742265059664792808575195196076072104129943519102265336353715832154563573494994319006183638990361458766694401811442424194329475049832298996084064636788023859961921536 rfl
  have hInt13 : (5015341086158485415214535591939500640312910462064121411562528779307374313421748083058218168133446609244492473258033755356149948827286862853488219991030495003212116011 : Int) * 1099511627776 < ((1581161802386 : Int)+1) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2745313398891354762421432959083480878073568468406257121246748583676906415967712584721970835525883477763424747800754037321678810279372582244536991363211976140038078463 rfl
  have hBridge14 : (rdn q11EdgeS002G035082P05AtanPositive.lo) = N3.frac (1581161802386) 1099511627776 := root129_rdn_cert (1581161802386 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((68187713623046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 68187713623046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 68187713623046874)
  have hInt16 : ((1581161802388 : Int)-1) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) < (5015341086161911645560252587193060704585604403133904652572725371077902393163473292836695466342486425978258909326516816893718546290897583154919345242577826205587869653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1021866705663465918648059168373415816216421662199916110133946236262908654060933939761967579414374267288624054455271937154249194751013325435606601669548189170142281727 rfl
  have hInt17 : (5015341086161911645560252587193060704585604403133904652572725371077902393163473292836695466342486425978258909326516816893718546290897583154919345242577826205587869653 : Int) * 1099511627776 ≤ (1581161802388 : Int) * ((68187713623046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2465711752892681652348568986786137165987090325308606347466518179568561335401772963966186895101870669241495095156924524361759090578191555805014454330451810829857718272 rfl
  have hBridge18 : (rup q11EdgeS002G035082P05AtanPositive.hi) = N3.frac (1581161802388) 1099511627776 := root129_rup_cert (1581161802388 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G035082P05AtanValue.lo = N3.frac (790580901193) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G035082P05AtanValue.hi = N3.frac (395290450597) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1581161802386 : Int) * 549755813888 = (790580901193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G035082P05AtanPositive.lo) = q11EdgeS002G035082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1581161802388 : Int) * 274877906944 = (395290450597 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G035082P05AtanPositive.hi) = q11EdgeS002G035082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G035082P05 : EV := ⟨⟨((-160413044935 : Rat) / 274877906944), ((-641652179737 : Rat) / 1099511627776)⟩, ⟨((927690370345 : Rat) / 2199023255552), ((927690370347 : Rat) / 2199023255552)⟩, ⟨((790580901193 : Rat) / 549755813888), ((395290450597 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G035082P05AtU_exact : edge q11EdgeS002G035082P05U q11EdgeS002G035082Y = q11EdgeS002G035082P05 := by
  refine q11Edge082_exact q11EdgeS002G035082P05U q11EdgeS002G035082Y q11EdgeS002G035082P05LogArgument q11EdgeS002G035082P05AtanArgument q11EdgeS002G035082P05LogValue q11EdgeS002G035082P05AtanValue q11EdgeS002G035082P05
    q11EdgeS002G035082P05LogArgument_exact q11EdgeS002G035082P05AtanArgument_exact q11EdgeS002G035082P05LogValue_exact q11EdgeS002G035082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G035082P05U = N3.frac (3808280577585406349213) (2519722417493751122500) := rfl
  have hBridge5 : q11EdgeS002G035082Y = N3.frac (203397472530000000) (1007888966997500449) := rfl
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
  have hInt17 : 0 < (2519722417493751122500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2519722417493751122499 rfl
  have hInt18 : (0 : Int) * 2519722417493751122500 ≤ (3808280577585406349213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3808280577585406349213 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G035082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007888966997500449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007888966997500448 rfl
  have hInt22 : (0 : Int) * 1007888966997500449 ≤ (203397472530000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203397472530000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G035082P05LogValue.lo = N3.frac (927690370345) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G035082P05LogValue.hi = N3.frac (927690370347) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (927690370345 : Int) * (2199023255552 : Int) = (927690370345 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.lo) = N3.frac (927690370345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (927690370347 : Int) * (2199023255552 : Int) = (927690370347 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.hi) = N3.frac (927690370347) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G035082P05AtanValue.lo = N3.frac (790580901193) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G035082P05AtanValue.hi = N3.frac (395290450597) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((927690370345 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1271332885207 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1271332885207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3808280577585406349213 : Int) * (-1271332885207 : Int) * (5540928193604464310016404357120000 : Int) = (-4841592334379435067402459883792091 : Int) * 2519722417493751122500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4841592334379435067402459883792091) (5540928193604464310016404357120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (203397472530000000 : Int) * (790580901193 : Int) * (4328850151253487742200315904 : Int) = (1256266852602702044752265625 : Int) * 1007888966997500449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G035082Y * q11EdgeS002G035082P05AtanValue.lo) = N3.frac (1256266852602702044752265625) (4328850151253487742200315904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4328850151253487742200315904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5540928193604464310016404357120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4841592334379435067402459883792091 : Int) * 4328850151253487742200315904 + (1256266852602702044752265625 : Int) * 5540928193604464310016404357120000) * (5540928193604464310016404357120000 : Int) = (-3233570763047976450119559883792091 : Int) * 5540928193604464310016404357120000 * 4328850151253487742200315904 := rfl
  have hBridge57 : ((q11EdgeS002G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P05AtanValue.lo)) = N3.frac (-3233570763047976450119559883792091) (5540928193604464310016404357120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((927690370347 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1271332885205 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1271332885205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2519722417493751122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1108185638720892862003280871424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3808280577585406349213 : Int) * (-1271332885205 : Int) * (1108185638720892862003280871424000 : Int) = (-968318466874363701249457814218733 : Int) * 2519722417493751122500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.hi) - (1 : Rat))) = N3.frac (-968318466874363701249457814218733) (1108185638720892862003280871424000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007888966997500449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2164425075626743871100157952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (203397472530000000 : Int) * (395290450597 : Int) * (2164425075626743871100157952 : Int) = (628133426302145543753203125 : Int) * 1007888966997500449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G035082Y * q11EdgeS002G035082P05AtanValue.hi) = N3.frac (628133426302145543753203125) (2164425075626743871100157952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1108185638720892862003280871424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2164425075626743871100157952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1108185638720892862003280871424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-968318466874363701249457814218733 : Int) * 2164425075626743871100157952 + (628133426302145543753203125 : Int) * 1108185638720892862003280871424000) * (1108185638720892862003280871424000 : Int) = (-646714152607665182847817814218733 : Int) * 1108185638720892862003280871424000 * 2164425075626743871100157952 := rfl
  have hBridge77 : ((q11EdgeS002G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P05AtanValue.hi)) = N3.frac (-646714152607665182847817814218733) (1108185638720892862003280871424000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5540928193604464310016404357120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-641652179740 : Int) * 5540928193604464310016404357120000 ≤ (-3233570763047976450119559883792091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1362274063189613258330013784080384 rfl
  have hInt80 : (-3233570763047976450119559883792091 : Int) * 1099511627776 < ((-641652179740 : Int)+1) * 5540928193604464310016404357120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4178654130414851051686390573039615 rfl
  have hBridge81 : (rdn ((q11EdgeS002G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P05AtanValue.lo))) = N3.frac (-641652179740) 1099511627776 := root129_rdn_cert (-641652179740 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1108185638720892862003280871424000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-641652179737 : Int)-1) * 1108185638720892862003280871424000 < (-646714152607665182847817814218733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178258818165568255520237464584191 rfl
  have hInt84 : (-646714152607665182847817814218733 : Int) * 1099511627776 ≤ (-641652179737 : Int) * 1108185638720892862003280871424000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 929926820555324606483043406839808 rfl
  have hBridge85 : (rup ((q11EdgeS002G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P05AtanValue.hi))) = N3.frac (-641652179737) 1099511627776 := root129_rup_cert (-641652179737 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G035082P05.g.lo = N3.frac (-160413044935) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-641652179740 : Int) * 274877906944 = (-160413044935 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P05AtanValue.lo))) = q11EdgeS002G035082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G035082P05.g.hi = N3.frac (-641652179737) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-641652179737 : Int) * 1099511627776 = (-641652179737 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G035082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G035082Y * q11EdgeS002G035082P05AtanValue.hi))) = q11EdgeS002G035082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G035082P05.l.lo = N3.frac (927690370345) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (927690370345 : Int) * 2199023255552 = (927690370345 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.lo) = q11EdgeS002G035082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G035082P05.l.hi = N3.frac (927690370347) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (927690370347 : Int) * 2199023255552 = (927690370347 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G035082P05LogValue.hi) = q11EdgeS002G035082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G035082P05.a.lo = N3.frac (790580901193) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (790580901193 : Int) * 549755813888 = (790580901193 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G035082P05AtanValue.lo = q11EdgeS002G035082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G035082P05.a.hi = N3.frac (395290450597) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (395290450597 : Int) * 274877906944 = (395290450597 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G035082P05AtanValue.hi = q11EdgeS002G035082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G035082P05_exact : edge (q11EdgeS002G035082X - pinnedEdge 5) q11EdgeS002G035082Y = q11EdgeS002G035082P05 := by
  rw [q11EdgeS002G035082P05U_exact]
  exact q11EdgeS002G035082P05AtU_exact

end Li2Lean.P0.Q11Data
end
